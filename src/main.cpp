#include <Arduino.h>
#include <Wire.h>
#include <SPI.h>
#include <U8g2lib.h>
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
#include "freertos/semphr.h"
#include <cstdio>
#include <cstring>
#include <cmath>
#include "soc/rtc_cntl_reg.h"
#include "driver/rtc_io.h"
#include "esp_system.h"
#include "esp_sleep.h"
#include "esp_heap_caps.h"
#include "nvs_flash.h"
#include "nvs.h"
#include "esp_random.h"
#include "esp_mac.h"
#include "mbedtls/sha256.h"
#include <WiFi.h>
#include <ArduinoJson.h>
#include <Adafruit_ADS1X15.h>
#include <SCL3300.h>

// Load switches (active high, keep ACTIVE for peripherals)
#define LD_SWCH_1 13
#define LD_SWCH_2 14

// I2C bus (shared)
#define I2C_SDA_GPIO 1
#define I2C_SCL_GPIO 2

// GNSS (u-blox MAX-M10S) on I2C (DDC)
#define GNSS_I2C_ADDR 0x42

#ifndef GNSS_ACQUIRE_TIMEOUT_MS
// Cold-start TTFF can be 30-90s depending on antenna + sky view.
#define GNSS_ACQUIRE_TIMEOUT_MS 60000UL
#endif

#define MAX_CYCLE_TIME_MS 120000
static unsigned long cycleStartTime = 0;
static bool isCycleTimeoutExceeded(void) {
  if (cycleStartTime == 0) return false;
  return (millis() - cycleStartTime > MAX_CYCLE_TIME_MS);
}

// Phase 2b: sleep and modem
#define uS_TO_S_FACTOR 1000000ULL
#define DEFAULT_SLEEP_TIME 120  // seconds
RTC_DATA_ATTR int customSleepDuration = DEFAULT_SLEEP_TIME;

// -------------------------------
// GNSS (NMEA over u-blox DDC/I2C)
// -------------------------------
struct GnssFix {
  bool valid = false;        // true if we saw a valid fix (RMC=A and/or GGA fixQuality>0)
  double lat_deg = 0.0;
  double lon_deg = 0.0;
  float speed_knots = 0.0f;
  float course_deg = 0.0f;
  float altitude_m = 0.0f;
  int fix_quality = 0;       // from GGA
  int sats_used = 0;         // from GGA
  float hdop = 0.0f;         // from GGA
  // RMC time/date (UTC)
  int utc_hh = -1, utc_mm = -1, utc_ss = -1;
  int utc_DD = -1, utc_MM = -1, utc_YY = -1; // YY=00..99
};

static GnssFix g_gnssLastFix;  // latest fix since wake (overwritten each cycle)

#define BC95_RX_PIN 44  // ESP32 RX connected to BC95 TX
#define BC95_TX_PIN 43  // ESP32 TX connected to BC95 RX
HardwareSerial bc95_modem(2);
static const char* SERVER_IP = "34.10.203.180";
static const int TCP_PORT = 8009;
static bool moduleInitialized = false;

// TCP receive: wait for server response after sending data
#define TCP_RECV_TIMEOUT_MS 15000   // How long to wait for server response
#define TCP_RECV_POLL_MS    1000    // Poll interval for AT+QIRD
#define TCP_RECV_BUFFER_SIZE 512    // Max command size from server

static bool usePSM = false;  // Set true to keep modem in PSM during sleep (VDD must stay HIGH)
#define PSM_ACTIVE_TIME "00100001"   // 1 minute
#define PSM_PERIODIC_TAU "00100001"  // 1 hour
static bool useEDRX = true;
#define EDRX_CYCLE "0011"  // 40.96 seconds

// If true: after sending telemetry, wait for a server response (AT+QIRD) and parse commands.
// If false: skip waiting entirely to minimize on-time.
static bool waitForServerResponse = false;

static uint64_t device_id = 0;
static char measurement_id[37] = {0};

static int batteryPercentage = 0;
static bool useFuelGauge = true;
#define MAX17048_I2C_ADDR 0x36
#define ADS1115_I2C_ADDR 0x48

#ifndef CALIBRATION_K_SIG1
#define CALIBRATION_K_SIG1 1.0f
#endif
#ifndef CALIBRATION_K_SIG3
#define CALIBRATION_K_SIG3 1.0f
#endif

static float lastSig1V = 0.0f;
static float lastSig3V = 0.0f;
Adafruit_ADS1115 ads;
static bool ads1115_initialized = false;

// ---- Minimal ADS1115 I2C driver (avoids Adafruit_BusIO calling Wire.begin() with default pins) ----
// We still use Adafruit_ADS1115 for gain/dataRate bookkeeping + computeVolts().
static bool ads1115WriteRegister(uint8_t reg, uint16_t value) {
  Wire.beginTransmission(ADS1115_I2C_ADDR);
  Wire.write(reg);
  Wire.write((uint8_t)(value >> 8));
  Wire.write((uint8_t)(value & 0xFF));
  return (Wire.endTransmission(true) == 0);
}

static bool ads1115ReadRegister(uint8_t reg, uint16_t& out) {
  Wire.beginTransmission(ADS1115_I2C_ADDR);
  Wire.write(reg);
  if (Wire.endTransmission(false) != 0) return false;
  int n = Wire.requestFrom((uint8_t)ADS1115_I2C_ADDR, (uint8_t)2, (uint8_t)true);
  if (n != 2) return false;
  out = ((uint16_t)Wire.read() << 8) | (uint16_t)Wire.read();
  return true;
}

static uint16_t adsGainToConfigBits(adsGain_t g) {
  switch (g) {
    case GAIN_TWOTHIRDS: return 0x0000; // +/-6.144V
    case GAIN_ONE:       return 0x0200; // +/-4.096V
    case GAIN_TWO:       return 0x0400; // +/-2.048V
    case GAIN_FOUR:      return 0x0600; // +/-1.024V
    case GAIN_EIGHT:     return 0x0800; // +/-0.512V
    case GAIN_SIXTEEN:   return 0x0A00; // +/-0.256V
    default:             return 0x0400;
  }
}

static bool ads1115InitLowLevel(void) {
  // Probe + read config register with retries.
  for (int i = 0; i < 3; i++) {
    Wire.beginTransmission(ADS1115_I2C_ADDR);
    if (Wire.endTransmission(true) != 0) {
      delay(5);
      continue;
    }
    uint16_t cfg;
    if (ads1115ReadRegister(0x01, cfg)) return true;
    delay(5);
  }
  return false;
}

// SCL3300 inclinometer (MISO=16, MOSI=15, SCK=17, CSB=18)
#define SCL3300_SCK  17
#define SCL3300_MISO 16
#define SCL3300_MOSI 15
#define SCL3300_CSB  18
#define NVS_NAMESPACE_SCL3300_CAL "scl3300_cal"
static SCL3300 inclinometer;
static float lastTiltX = 0.0f, lastTiltY = 0.0f, lastTiltZ = 0.0f;
static float lastTempC = 0.0f;
static bool scl3300DataValid = false;
static bool scl3300ZeroValid = false;
static float zeroAngX = 0.0f, zeroAngY = 0.0f, zeroAngZ = 0.0f;

#ifndef I2C_CLOCK_HZ
// Conservative default. If the bus is marginal (long wires / weak pullups / multiple devices),
// reads can fail even though address ACKs during scan succeed.
#define I2C_CLOCK_HZ 50000UL
#endif
// Keep a single I2C clock for the whole bus. Switching speeds between devices (OLED 400k vs ADS 100k)
// was a common source of flaky behavior on ESP32-S3 when additional peripherals were added.

// Phase 1c: I2C and OLED
static bool i2c_bus_initialized = false;

static void i2cBusRecover(void) {
  Serial.println("Attempting I2C bus recovery...");
  pinMode(I2C_SDA_GPIO, INPUT_PULLUP);
  pinMode(I2C_SCL_GPIO, INPUT_PULLUP);
  if (digitalRead(I2C_SDA_GPIO) == LOW) {
    Serial.println("SDA stuck LOW, toggling SCL to release...");
    pinMode(I2C_SCL_GPIO, OUTPUT);
    for (int i = 0; i < 16; i++) {
      digitalWrite(I2C_SCL_GPIO, LOW);
      delayMicroseconds(5);
      digitalWrite(I2C_SCL_GPIO, HIGH);
      delayMicroseconds(5);
      if (digitalRead(I2C_SDA_GPIO) == HIGH) {
        Serial.printf("I2C bus released after %d SCL toggles\n", i + 1);
        break;
      }
    }
    pinMode(I2C_SDA_GPIO, OUTPUT);
    digitalWrite(I2C_SDA_GPIO, LOW);
    delayMicroseconds(5);
    digitalWrite(I2C_SCL_GPIO, HIGH);
    delayMicroseconds(5);
    digitalWrite(I2C_SDA_GPIO, HIGH);
    delayMicroseconds(5);
    pinMode(I2C_SDA_GPIO, INPUT_PULLUP);
    pinMode(I2C_SCL_GPIO, INPUT_PULLUP);
  } else {
    Serial.println("SDA is HIGH, bus appears OK");
  }
}

static void initI2CBusOnce(void) {
  if (i2c_bus_initialized) return;
  Serial.printf("Initializing I2C bus (SDA: GPIO%d, SCL: GPIO%d, %lu Hz)...\n",
                I2C_SDA_GPIO, I2C_SCL_GPIO, (unsigned long)I2C_CLOCK_HZ);
  i2cBusRecover();
  // Ensure pullups even if external pullups are weak/missing.
  pinMode(I2C_SDA_GPIO, INPUT_PULLUP);
  pinMode(I2C_SCL_GPIO, INPUT_PULLUP);
  delay(5);
  Wire.begin(I2C_SDA_GPIO, I2C_SCL_GPIO);
  Wire.setClock(I2C_CLOCK_HZ);
  Wire.setTimeOut(100);
  i2c_bus_initialized = true;
  Serial.println("I2C bus initialized");
}

static void i2cScan(void) {
  // Full bus scans can worsen an already-marginal bus (and some devices dislike scans).
  // Keep this for manual debugging only.
  Serial.println("I2C bus scan (0x08-0x77):");
  int found = 0;
  for (uint8_t addr = 0x08; addr <= 0x77; addr++) {
    Wire.beginTransmission(addr);
    uint8_t err = Wire.endTransmission(true);
    if (err == 0) {
      Serial.printf("  0x%02X", addr);
      if (addr == ADS1115_I2C_ADDR) Serial.print(" [ADS1115]");
      if (addr == MAX17048_I2C_ADDR) Serial.print(" [MAX17048]");
      Serial.println();
      found++;
    }
  }
  if (found == 0) Serial.println("  No devices found");
  else Serial.printf("  Found %d device(s)\n", found);
}

static void i2cQuickProbe(void) {
  auto probe = [](uint8_t addr, const char* name) {
    Wire.beginTransmission(addr);
    uint8_t e = Wire.endTransmission(true);
    Serial.printf("[DBG] I2C probe 0x%02X (%s) err=%u\n", addr, name, (unsigned)e);
  };
  probe(ADS1115_I2C_ADDR, "ADS1115");
  probe(MAX17048_I2C_ADDR, "MAX17048");
  probe(0x3C, "OLED?");
}

// -------------------------------
// GNSS (u-blox MAX-M10S) helpers
// -------------------------------
static bool nmeaChecksumOK(const String& line) {
  // Accept both with and without checksum. If '*' present, validate.
  int star = line.indexOf('*');
  if (star < 0) return true;
  if (star + 2 >= (int)line.length()) return false;
  uint8_t calc = 0;
  int start = (line.length() > 0 && line[0] == '$') ? 1 : 0;
  for (int i = start; i < star; i++) calc ^= (uint8_t)line[i];
  char h1 = line[star + 1];
  char h2 = line[star + 2];
  auto hexVal = [](char c) -> int {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    return -1;
  };
  int v1 = hexVal(h1), v2 = hexVal(h2);
  if (v1 < 0 || v2 < 0) return false;
  uint8_t got = (uint8_t)((v1 << 4) | v2);
  return got == calc;
}

static double nmeaDegMinToDecimal(const String& ddmm, const String& hemi) {
  // ddmm.mmmm (lat) or dddmm.mmmm (lon)
  if (ddmm.length() < 4) return 0.0;
  int dot = ddmm.indexOf('.');
  int minStart = (dot == -1) ? (ddmm.length() - 2) : (dot - 2);
  if (minStart <= 0) return 0.0;
  double deg = ddmm.substring(0, minStart).toDouble();
  double minutes = ddmm.substring(minStart).toDouble();
  double dec = deg + minutes / 60.0;
  if (hemi == "S" || hemi == "W") dec = -dec;
  return dec;
}

static bool splitNmeaCSV(const String& body, String* out, int maxFields, int& outCount) {
  outCount = 0;
  int start = 0;
  while (outCount < maxFields) {
    int comma = body.indexOf(',', start);
    if (comma == -1) {
      out[outCount++] = body.substring(start);
      return true;
    }
    out[outCount++] = body.substring(start, comma);
    start = comma + 1;
  }
  return true;
}

static void gnssApplyRMC(const String& body, GnssFix& fix) {
  // $G?RMC,time,status,lat,N,lon,E,speed,course,date,...
  String f[16];
  int n = 0;
  splitNmeaCSV(body, f, 16, n);
  if (n < 10) return;
  const String& t = f[1];
  const String& status = f[2];
  const String& lat = f[3];
  const String& latH = f[4];
  const String& lon = f[5];
  const String& lonH = f[6];
  const String& spd = f[7];
  const String& crs = f[8];
  const String& date = f[9];

  if (t.length() >= 6) {
    fix.utc_hh = t.substring(0, 2).toInt();
    fix.utc_mm = t.substring(2, 4).toInt();
    fix.utc_ss = t.substring(4, 6).toInt();
  }
  if (date.length() >= 6) {
    fix.utc_DD = date.substring(0, 2).toInt();
    fix.utc_MM = date.substring(2, 4).toInt();
    fix.utc_YY = date.substring(4, 6).toInt();
  }

  if (status == "A") {
    if (lat.length() > 0 && lon.length() > 0) {
      fix.lat_deg = nmeaDegMinToDecimal(lat, latH);
      fix.lon_deg = nmeaDegMinToDecimal(lon, lonH);
    }
    fix.speed_knots = spd.toFloat();
    fix.course_deg = crs.toFloat();
    // Mark valid if status is A and we have a plausible lat/lon
    if (std::fabs(fix.lat_deg) > 0.001 || std::fabs(fix.lon_deg) > 0.001) fix.valid = true;
  }
}

static void gnssApplyGGA(const String& body, GnssFix& fix) {
  // $G?GGA,time,lat,N,lon,E,quality,numSV,HDOP,alt,M,...
  String f[20];
  int n = 0;
  splitNmeaCSV(body, f, 20, n);
  if (n < 10) return;
  const String& lat = f[2];
  const String& latH = f[3];
  const String& lon = f[4];
  const String& lonH = f[5];
  fix.fix_quality = f[6].toInt();
  fix.sats_used = f[7].toInt();
  fix.hdop = f[8].toFloat();
  fix.altitude_m = f[9].toFloat();

  if (fix.fix_quality > 0) {
    if (lat.length() > 0 && lon.length() > 0) {
      fix.lat_deg = nmeaDegMinToDecimal(lat, latH);
      fix.lon_deg = nmeaDegMinToDecimal(lon, lonH);
    }
    if (std::fabs(fix.lat_deg) > 0.001 || std::fabs(fix.lon_deg) > 0.001) fix.valid = true;
  }
}

static size_t gnssDdcReadPayload(uint8_t* out, size_t outMax, uint16_t* availOut = nullptr) {
  // u-blox DDC/I2C read pattern:
  // Each read starts with a 2-byte big-endian "bytes available" header,
  // followed by up to that many payload bytes.
  //
  // Important: avoid doing a separate "avail" transaction + a separate "payload" transaction,
  // because each transaction starts with the 2-byte header.
  // So we read (2 + outMax) bytes in one go, then use the header to decide
  // how many of the remaining bytes are valid payload.

  if (outMax == 0) return 0;
  size_t req = 2 + outMax;
  if (req > 255) req = 255; // Wire.requestFrom() length is uint8_t

  int n = Wire.requestFrom((uint8_t)GNSS_I2C_ADDR, (uint8_t)req, (uint8_t)true);
  if (n < 2) return 0;

  uint8_t msb = (uint8_t)Wire.read();
  uint8_t lsb = (uint8_t)Wire.read();
  uint16_t avail = (uint16_t)((msb << 8) | lsb);
  if (availOut) *availOut = avail;

  size_t toCopy = min((size_t)avail, outMax);
  size_t got = 0;
  while (Wire.available() && got < toCopy) {
    out[got++] = (uint8_t)Wire.read();
  }

  // Drain any remaining bytes from this request (padding / unused)
  while (Wire.available()) (void)Wire.read();

  return got;
}

static bool gnssReadLatestFixSinceWake(GnssFix& outFix, unsigned long timeoutMs) {
  outFix = GnssFix{};

  // Probe address first (fast fail if GNSS is off)
  Wire.beginTransmission(GNSS_I2C_ADDR);
  if (Wire.endTransmission(true) != 0) {
    Serial.println("[GNSS] No ACK on I2C (0x42)");
    return false;
  }

  // Give module a moment after rail-enable.
  delay(50);

  // Flush any backlog/partial boot noise for a short time.
  unsigned long flushStart = millis();
  while (millis() - flushStart < 150) {
    uint16_t avail = 0;
    uint8_t dump[64];
    size_t got = gnssDdcReadPayload(dump, sizeof(dump), &avail);
    if (avail == 0 || got == 0) break;
    delay(5);
  }

  String lineBuf;
  lineBuf.reserve(160);

  bool sawRmcA = false;
  bool sawGgaFix = false;

  unsigned long start = millis();
  while (millis() - start < timeoutMs) {
    uint16_t avail = 0;
    // Read in chunks (single transaction each loop).
    uint8_t chunk[96];
    size_t got = gnssDdcReadPayload(chunk, sizeof(chunk), &avail);
    if (avail == 0 || got == 0) {
      delay(20);
      continue;
    }

    for (size_t i = 0; i < got; i++) {
      char c = (char)chunk[i];
      if (c == '\r') continue;
      if (c == '\n') {
        String line = lineBuf;
        lineBuf = "";
        line.trim();
        if (line.length() == 0) continue;
        if (line[0] != '$') continue;
        if (!nmeaChecksumOK(line)) continue;

        // Strip leading '$' and optional checksum
        int star = line.indexOf('*');
        String noCk = (star >= 0) ? line.substring(1, star) : line.substring(1);

        // Sentence type is first field (e.g. GNRMC, GPGGA)
        int comma = noCk.indexOf(',');
        if (comma < 0) continue;
        String type = noCk.substring(0, comma);
        String body = noCk; // includes type as field[0]

        if (type.endsWith("RMC")) {
          gnssApplyRMC(body, outFix);
          if (outFix.valid) sawRmcA = true;
        } else if (type.endsWith("GGA")) {
          gnssApplyGGA(body, outFix);
          if (outFix.fix_quality > 0) sawGgaFix = true;
        }

        // Consider fix complete when we have both indicators.
        if (sawRmcA && sawGgaFix && outFix.valid) {
          return true;
        }
      } else {
        if (lineBuf.length() < 200) lineBuf += c;
      }
    }
  }

  return outFix.valid;
}

// Used only in CALIBRATION_MODE (and for any mode that needs explicit init)
static bool initADS1115(void) {
  ads.setGain(GAIN_TWO);
  ads.setDataRate(RATE_ADS1115_128SPS);
  if (!ads1115InitLowLevel()) {
    Serial.println("ADS1115 not found (low-level)");
    return false;
  }
  return true;
}

static bool readADS1115Signals(float& sig1V, float& sig3V) {
  // Low-level, single-shot conversions with bounded delays (no busy-wait loops).
  Serial.printf("[DBG] ADS: Wire clock=%lu Hz\n", (unsigned long)Wire.getClock());

  uint16_t cfg = 0;
  // Common bits
  const uint16_t OS_SINGLE = 0x8000;
  const uint16_t MODE_SINGLE = 0x0100;
  const uint16_t COMP_QUE_DISABLE = 0x0003;
  const uint16_t PGA = adsGainToConfigBits(ads.getGain());
  const uint16_t DR = ads.getDataRate();

  auto readDiff = [&](uint16_t muxBits, int16_t& outCounts) -> bool {
    // Write config
    cfg = OS_SINGLE | muxBits | PGA | MODE_SINGLE | DR | COMP_QUE_DISABLE;
    if (!ads1115WriteRegister(0x01, cfg)) return false;

    // Wait for conversion; at 128SPS it's ~7.8ms. Give margin.
    delay(12);

    uint16_t raw;
    if (!ads1115ReadRegister(0x00, raw)) return false;
    outCounts = (int16_t)raw;
    return true;
  };

  // MUX bits for ADS1115
  const uint16_t MUX_DIFF_0_1 = 0x0000; // AIN0-AIN1
  const uint16_t MUX_DIFF_0_3 = 0x1000; // AIN0-AIN3

  // Quick probe
  Wire.beginTransmission(ADS1115_I2C_ADDR);
  if (Wire.endTransmission(true) != 0) return false;

  int16_t adc0_1 = 0, adc0_3 = 0;
  if (!readDiff(MUX_DIFF_0_1, adc0_1)) return false;
  if (!readDiff(MUX_DIFF_0_3, adc0_3)) return false;

  sig1V = -ads.computeVolts(adc0_1);  // negate: AIN1-AIN0
  sig3V = -ads.computeVolts(adc0_3);  // negate: AIN3-AIN0
  return true;
}

// OLED: SSD1315 compatible with SSD1306 driver, 128x64, HW I2C
U8G2_SSD1306_128X64_NONAME_F_HW_I2C u8g2(U8G2_R2, U8X8_PIN_NONE);

static bool showOLED = true;

struct OLEDStatus {
  int signalRSSI = 99;      // 0-31 or 99=unknown (CSQ)
  int networkHour = -1;
  int networkMinute = -1;
  int batteryPercent = -1;
  String statusLine1;
  String statusLine2;
  int progress = 0;
  bool showProgress = false;
} oledStatus;

static void oled_status(const char* line1, const char* line2, int progress);

static void oled_layout_main(void) {
  oled_status("Ready", "", -1);
}

static void oled_update(void) {
  if (!showOLED) return;
  // #region agent log
  static int oledCallCount = 0;
  oledCallCount++;
  if (oledCallCount <= 3) {
    Serial.printf("[DBG] H8: oled_update #%d, Wire clock=%lu Hz\n", oledCallCount, (unsigned long)Wire.getClock());
    // Probe common SSD1306 addresses
    for (uint8_t a : {(uint8_t)0x3C, (uint8_t)0x3D}) {
      Wire.beginTransmission(a);
      uint8_t e = Wire.endTransmission();
      Serial.printf("[DBG] H8: OLED probe 0x%02X=%d\n", a, e);
    }
  }
  // #endregion
  u8g2.clearBuffer();
  u8g2.setFont(u8g2_font_6x10_tf);

  // Line 1 (y=8): Status bar - Signal, Time, Battery
  int bars = 0;
  if (oledStatus.signalRSSI != 99 && oledStatus.signalRSSI >= 0) {
    if (oledStatus.signalRSSI >= 25) bars = 5;
    else if (oledStatus.signalRSSI >= 20) bars = 4;
    else if (oledStatus.signalRSSI >= 15) bars = 3;
    else if (oledStatus.signalRSSI >= 10) bars = 2;
    else if (oledStatus.signalRSSI >= 5) bars = 1;
  }
  char sigStr[12];
  snprintf(sigStr, sizeof(sigStr), "S[%s%s%s%s%s]",
           bars >= 1 ? "|" : "-", bars >= 2 ? "|" : "-", bars >= 3 ? "|" : "-",
           bars >= 4 ? "|" : "-", bars >= 5 ? "|" : "-");
  u8g2.drawStr(0, 8, sigStr);

  char timeStr[8];
  if (oledStatus.networkHour >= 0 && oledStatus.networkMinute >= 0) {
    snprintf(timeStr, sizeof(timeStr), "%02d:%02d", oledStatus.networkHour, oledStatus.networkMinute);
  } else {
    snprintf(timeStr, sizeof(timeStr), "--:--");
  }
  u8g2.drawStr(52, 8, timeStr);

  char batStr[8];
  if (oledStatus.batteryPercent >= 0) {
    snprintf(batStr, sizeof(batStr), "B%d%%", oledStatus.batteryPercent);
  } else {
    snprintf(batStr, sizeof(batStr), "B--%%");
  }
  int batWidth = u8g2.getStrWidth(batStr);
  u8g2.drawStr(128 - batWidth, 8, batStr);

  u8g2.drawHLine(0, 11, 128);

  if (oledStatus.statusLine1.length() > 0) {
    u8g2.drawStr(0, 22, oledStatus.statusLine1.c_str());
  }
  if (oledStatus.statusLine2.length() > 0) {
    u8g2.drawStr(0, 32, oledStatus.statusLine2.c_str());
  }
  if (oledStatus.showProgress) {
    u8g2.drawFrame(0, 55, 128, 9);
    int fillWidth = (oledStatus.progress * 126) / 100;
    if (fillWidth > 0) {
      u8g2.drawBox(1, 56, fillWidth, 7);
    }
  }
  u8g2.sendBuffer();
}

static void oled_status(const char* line1, const char* line2 = "", int progress = -1) {
  if (!showOLED) return;
  oledStatus.statusLine1 = line1;
  oledStatus.statusLine2 = line2;
  if (progress >= 0) {
    oledStatus.progress = progress;
    oledStatus.showProgress = true;
  } else {
    oledStatus.showProgress = false;
  }
  oled_update();
}

static void oled_splash(void) {
  u8g2.clearBuffer();
  u8g2.setFont(u8g2_font_4x6_tf);
  u8g2.drawStr(0, 10, " _     _                 _");
  u8g2.drawStr(0, 18, "(_)___| |_  _ __  __ _ _(_)__");
  u8g2.drawStr(0, 26, "| / _ \\  _|| '  \\/ _` / _` / _|");
  u8g2.drawStr(0, 34, "|_\\___/\\__||_|_|_\\__,_\\__, \\__|");
  u8g2.drawStr(0, 42, "                      |___/");
  u8g2.setFont(u8g2_font_5x7_tf);
  u8g2.drawStr(20, 58, "NB-SLPIS v1.0");
  u8g2.sendBuffer();
}

// Mutex so Serial output is not interleaved (Serial is not thread-safe)
static SemaphoreHandle_t s_serialMutex = NULL;

static void configurePSM(void);
static void prepareModuleForPSM(void);
static void wakeModuleFromPSM(void);

// Phase 2b: full enterSleepMode (PSM optional; timer + VDD off)
static void enterSleepMode(void) {
  Serial.println("Preparing for sleep...");

  if (usePSM) {
    Serial.println("Configuring NB-IoT PSM...");
    configurePSM();
    prepareModuleForPSM();
  }

  // 1) Stop radios
  WiFi.disconnect(true);
  WiFi.mode(WIFI_OFF);
  btStop();

  // 2) Sleep timer
  esp_sleep_enable_timer_wakeup((uint64_t)customSleepDuration * uS_TO_S_FACTOR);
  Serial.printf("Setup ESP32 to sleep for %d seconds\n", customSleepDuration);

  // 3) OLED sleep message
  char sleepMsg[24];
  snprintf(sleepMsg, sizeof(sleepMsg), "Sleep %ds", customSleepDuration);
  oled_status("SLEEPING...", sleepMsg, -1);

  // 4) Power down switchable peripherals before deep sleep
  // LD_SWCH_1: camera + GNSS
  // LD_SWCH_2: SLPIS, DS18B20, ADS1115, OLED
  digitalWrite(LD_SWCH_1, LOW);
  digitalWrite(LD_SWCH_2, LOW);
  delay(100);
  Serial.println("Going to sleep now");
  Serial.flush();
  esp_deep_sleep_start();
}

// Phase 2b: BC95 AT command layer
static void modemFlushInput(unsigned long drainMs = 0) {
  unsigned long start = millis();
  while (bc95_modem.available() || (drainMs > 0 && (millis() - start) < drainMs)) {
    while (bc95_modem.available()) {
      (void)bc95_modem.read();
    }
    if (drainMs == 0) break;
  }
}

static int waitForAnyOf(const char* token1, const char* token2, unsigned long timeoutMs, String& out) {
  out = "";
  unsigned long start = millis();
  delay(10);
  while (millis() - start < timeoutMs) {
    while (bc95_modem.available()) {
      char c = (char)bc95_modem.read();
      out += c;
      if (token1 && strstr(out.c_str(), token1)) return 1;
      if (token2 && strstr(out.c_str(), token2)) return 2;
    }
    delay(10);
  }
  return 0;
}

static bool waitForQIOPEN(int connectID, unsigned long timeoutMs, const String& existingResponse) {
  String qiopenPattern = String("+QIOPEN: ") + String(connectID) + ",";
  if (existingResponse.length() > 0 && existingResponse.indexOf(qiopenPattern) != -1) {
    int start = existingResponse.indexOf(qiopenPattern);
    String resultPart = existingResponse.substring(start + qiopenPattern.length());
    int resultCode = resultPart.toInt();
    return (resultCode == 0);
  }
  String resp;
  int which = waitForAnyOf(qiopenPattern.c_str(), nullptr, timeoutMs, resp);
  if (which == 1) {
    int start = resp.indexOf(qiopenPattern);
    if (start != -1) {
      String resultPart = resp.substring(start + qiopenPattern.length());
      int resultCode = resultPart.toInt();
      return (resultCode == 0);
    }
  }
  return false;
}

static bool waitForSendResult(unsigned long timeoutMs, const String& existingResponse) {
  if (existingResponse.length() > 0) {
    if (existingResponse.indexOf("SEND OK") != -1) return true;
    if (existingResponse.indexOf("SEND FAIL") != -1) return false;
  }
  String resp;
  int which = waitForAnyOf("SEND OK", "SEND FAIL", timeoutMs, resp);
  if (which == 1) return true;
  if (which == 2) return false;
  return false;
}

static String sendATCommand(const String& cmd, unsigned long waitMs = 1000) {
  modemFlushInput(5);
  bc95_modem.print(cmd + "\r\n");
  String response;
  bool seenTerminator = false;
  unsigned long start = millis();
  while (millis() - start < waitMs) {
    while (bc95_modem.available()) {
      char c = (char)bc95_modem.read();
      response += c;
      if (response.indexOf("\r\nOK") != -1 || response.indexOf("\r\nERROR") != -1) {
        seenTerminator = true;
      }
    }
    if (seenTerminator) break;
  }
  response.trim();
  return response;
}

/** Update oledStatus.signalRSSI from AT+CSQ (0-31 or 99). */
static void updateOledSignalFromCSQ(void) {
  String csqResponse = sendATCommand("AT+CSQ", 1000);
  int csqPos = csqResponse.indexOf("+CSQ:");
  if (csqPos != -1) {
    int commaPos = csqResponse.indexOf(',', csqPos);
    if (commaPos != -1) {
      String rssiStr = csqResponse.substring(csqPos + 5, commaPos);
      rssiStr.trim();
      int rssi = rssiStr.toInt();
      oledStatus.signalRSSI = rssi;
    }
  }
}

/** Parse network time from AT+CCLK response. Expected: "25/06/08,07:29:51+08" (quoted). */
static bool parseNetworkTime(const String& timeResponse, int& hour, int& minute) {
  int commaIndex = timeResponse.indexOf(',');
  if (commaIndex == -1) return false;
  String timePart = timeResponse.substring(commaIndex + 1);
  int colonIndex = timePart.indexOf(':');
  if (colonIndex == -1) return false;
  hour = timePart.substring(0, colonIndex).toInt();
  minute = timePart.substring(colonIndex + 1, colonIndex + 3).toInt();
  return true;
}

/** Query network time via AT+CCLK? and set hour/minute. */
static bool queryNetworkTime(int& hour, int& minute, String& rawOut) {
  rawOut = "";
  modemFlushInput(10);
  String resp = sendATCommand("AT+CCLK?", 1000);
  if (resp.indexOf("+CCLK:") == -1) {
    String extra;
    int which = waitForAnyOf("+CCLK:", nullptr, 2000, extra);
    if (which == 0) return false;
    resp += extra;
  }
  int idx = resp.lastIndexOf("+CCLK:");
  if (idx < 0) idx = resp.indexOf("+CCLK:");
  if (idx < 0) return false;
  int lineEnd = resp.indexOf('\n', idx);
  String line = (lineEnd > idx) ? resp.substring(idx, lineEnd) : resp.substring(idx);
  rawOut = line;
  int q1 = line.indexOf('"');
  int q2 = (q1 >= 0) ? line.indexOf('"', q1 + 1) : -1;
  String toParse = (q1 >= 0 && q2 > q1) ? line.substring(q1, q2 + 1) : line;
  return parseNetworkTime(toParse, hour, minute);
}

static bool waitForModuleBoot(int maxAttempts, int delayMs) {
  Serial.println("Waiting for NB-IoT module to boot...");
  oled_status("wait module", "boot", -1);
  for (int attempt = 1; attempt <= maxAttempts; attempt++) {
    modemFlushInput(20);
    bc95_modem.print("AT\r\n");
    delay(100);
    String response = "";
    unsigned long startTime = millis();
    while (millis() - startTime < 500) {
      if (bc95_modem.available()) {
        char c = (char)bc95_modem.read();
        response += c;
      }
    }
    if (response.indexOf("OK") != -1) {
      Serial.printf("Module responded after %d attempts\n", attempt);
      oled_status("module boot", "OK", -1);
      modemFlushInput(50);
      return true;
    }
    if (attempt % 5 == 0) {
      Serial.printf("Still waiting... attempt %d/%d\n", attempt, maxAttempts);
    }
    delay(delayMs);
  }
  Serial.println("WARNING: Module did not respond");
  oled_status("module boot", "FAIL", -1);
  return false;
}

static void configurePSM(void) {
  if (!usePSM) {
    sendATCommand("AT+CPSMS=0", 1000);
    sendATCommand("AT+QSCLK=0", 1000);
    return;
  }
  Serial.println("Configuring PSM...");
  oled_status("config PSM", "mode", -1);
  sendATCommand("AT+QNBIOTEVENT=1,1", 1000);
  if (useEDRX) {
    String edrxCmd = String("AT+CEDRXS=1,5,\"") + EDRX_CYCLE + "\"";
    sendATCommand(edrxCmd, 2000);
  } else {
    sendATCommand("AT+CEDRXS=0,5", 1000);
  }
  String psmCmd = String("AT+CPSMS=1,,,\"") + PSM_PERIODIC_TAU + "\",\"" + PSM_ACTIVE_TIME + "\"";
  sendATCommand(psmCmd, 2000);
  sendATCommand("AT+QSCLK=1", 1000);
  sendATCommand("AT&W", 500);
  sendATCommand("AT+CEREG=4", 500);
  sendATCommand("AT+CEREG?", 1000);
  oled_status("PSM config", "done", -1);
}

static void prepareModuleForPSM(void) {
  if (!usePSM) return;
  Serial.println("Preparing module for PSM...");
  oled_status("prepare PSM", "sleep", -1);
  sendATCommand("AT+QICLOSE=0", 500);
  sendATCommand("AT+QICLOSE=1", 500);
  sendATCommand("AT+QICLOSE=2", 500);
  delay(300);
  String psmStatus = sendATCommand("AT+CPSMS?", 1000);
  if (psmStatus.indexOf("1,") == -1 && psmStatus.indexOf(": 1") == -1) {
    String psmCmd = String("AT+CPSMS=1,,,\"") + PSM_PERIODIC_TAU + "\",\"" + PSM_ACTIVE_TIME + "\"";
    sendATCommand(psmCmd, 1000);
  }
  String sclkStatus = sendATCommand("AT+QSCLK?", 500);
  if (sclkStatus.indexOf("1") == -1) {
    sendATCommand("AT+QSCLK=1", 500);
  }
  oled_status("PSM ready", "3.3uA", -1);
}

static void wakeModuleFromPSM(void) {
  if (!usePSM) return;
  Serial.println("Waking module from PSM...");
  oled_status("wake from", "PSM", -1);
  bc95_modem.print("AT\r\n");
  delay(100);
  modemFlushInput(50);
  String response = sendATCommand("AT", 1000);
  if (response.indexOf("OK") != -1) {
    Serial.println("Module woke from PSM");
    oled_status("PSM wake", "OK", -1);
  } else {
    delay(200);
    response = sendATCommand("AT", 1000);
    if (response.indexOf("OK") != -1) {
      oled_status("PSM wake", "OK", -1);
    } else {
      Serial.println("Warning: Module not responding after PSM wake");
      oled_status("PSM wake", "FAIL", -1);
    }
  }
  String ceregCheck = sendATCommand("AT+CEREG?", 1500);
  if (ceregCheck.indexOf(",1") != -1 || ceregCheck.indexOf(",5") != -1) {
    Serial.println("Network registration preserved after PSM");
  }
}

static void initializeModule(void) {
  sendATCommand("AT", 500);
  sendATCommand("ATE0", 100);

  Serial.println("Checking network registration status...");
  String cgattCheck = sendATCommand("AT+CGATT?", 1500);
  String ceregCheck = sendATCommand("AT+CEREG?", 1500);

  bool alreadyAttached = (cgattCheck.indexOf("+CGATT: 1") != -1);
  bool alreadyRegistered = (ceregCheck.indexOf(",1") != -1 || ceregCheck.indexOf(",5") != -1);

  if (alreadyAttached && alreadyRegistered) {
    Serial.println("Module already registered! Minimal setup...");
    sendATCommand("AT+CMEE=2", 500);
    sendATCommand("AT+QSCLK=0", 500);
    sendATCommand("AT+CFUN=1", 2000);
    String cgattVerify = sendATCommand("AT+CGATT?", 1000);
    if (cgattVerify.indexOf("+CGATT: 1") == -1) {
      Serial.println("Warning: Network not attached, reattach...");
      sendATCommand("AT+CGATT=1", 5000);
      delay(2000);
    }
    modemFlushInput(20);
    moduleInitialized = true;
    Serial.println("Minimal setup complete. Module ready.");
    return;
  }

  Serial.println("Module not registered. Full initialization...");
  oled_status("init module", "start", -1);
  sendATCommand("AT+CMEE=2", 500);

  Serial.println("Rebooting module...");
  oled_status("module reboot", "wait", -1);
  sendATCommand("AT&F0", 1000);
  Serial.println("Configuring APN (sensor.net, Honzova simka)..."); //simky od Honzy sensor.net; moje simky iot.1nce.net
  sendATCommand("AT+QCGDEFCONT=\"IP\",\"sensor.net\"", 2000);
  sendATCommand("AT+NRB", 1000);
  Serial.println("Waiting for module reboot...");
  delay(4000);
  sendATCommand("AT", 500);
  sendATCommand("ATE0", 500);
  sendATCommand("AT+QSCLK=0", 500);
  Serial.println("Setting CFUN=1...");
  oled_status("set CFUN", "1", -1);
  sendATCommand("AT+CFUN=1", 3000);
  Serial.println("Waiting for SIM (CPIN)...");
  oled_status("SIM wait", "CPIN", -1);
  bool simReady = false;
  for (int attempt = 0; attempt < 20 && !simReady; attempt++) {
    String cpin = sendATCommand("AT+CPIN?", 800);
    if (cpin.indexOf("READY") != -1) {
      simReady = true;
      break;
    }
    delay(500);
  }
  if (!simReady) {
    Serial.println("ERROR: SIM not ready");
    oled_status("SIM not", "ready", -1);
  }
  Serial.println("Attaching to network...");
  oled_status("attach", "CGATT=1", -1);
  sendATCommand("AT+CGATT=1", 1000);
  sendATCommand("AT+COPS=0", 630);

  String CEREGresponse;
  int ceregChecks = 0;
  const int MAX_CEREG_CHECKS = 300;  // 300 * 2s = 10 min (new modules may need longer)
  bool registered = false;
  bool registrationDenied = false;
  do {
    ceregChecks++;
    CEREGresponse = sendATCommand("AT+CEREG?", 2000);

    // Parse CEREG stat: 0=not searching, 1=home, 2=searching, 3=denied, 5=roaming
    int ceregStat = -1;
    int ceregPos = CEREGresponse.indexOf("+CEREG:");
    if (ceregPos != -1) {
      int commaPos = CEREGresponse.indexOf(',', ceregPos);
      if (commaPos != -1 && commaPos + 1 < (int)CEREGresponse.length()) {
        ceregStat = CEREGresponse.charAt(commaPos + 1) - '0';
      }
    }

    if (ceregStat == 1) {
      registered = true;
      oled_status("network home", "OK", -1);
      break;
    }
    if (ceregStat == 5) {
      registered = true;
      oled_status("network roam", "OK", -1);
      break;
    }
    if (ceregStat == 3) {
      registrationDenied = true;
      Serial.println("ERROR: Registration denied by network");
      break;
    }

    // Every 5 checks (~10s): log progress so user sees module is trying
    if (ceregChecks % 5 == 1) {
      String cgattResp = sendATCommand("AT+CGATT?", 1000);
      int cgatt = (cgattResp.indexOf("+CGATT: 1") != -1) ? 1 : 0;
      const char* ceregStr = (ceregStat == 2) ? "searching" : (ceregStat == 0) ? "idle" : "?";
      Serial.printf("  [%d/%d] CEREG: %d (%s), CGATT: %d\n",
                    ceregChecks, MAX_CEREG_CHECKS, ceregStat, ceregStr, cgatt);
      if (ceregStat == 2) {
        oled_status("searching", String(ceregChecks).c_str(), -1);
      }
    }

    delay(2000);
  } while (!registered && !registrationDenied && ceregChecks < MAX_CEREG_CHECKS);

  if (registered) {
    Serial.println("Network registered successfully!");
    String cgpaddrVerify = sendATCommand("AT+CGPADDR", 1000);
  } else if (registrationDenied) {
    Serial.println("ERROR: Registration denied by network");
    oled_status("network", "denied", -1);
  } else {
    Serial.println("ERROR: Failed to register on network (timeout)");
    oled_status("network", "error timeout", -1);
  }
  String cgattResponse = sendATCommand("AT+CGATT?", 1000);
  moduleInitialized = registered;
  Serial.printf("Module init complete. Status: %s\n", moduleInitialized ? "OK" : "Failed");
}

// Phase 2b: optional sensors (SHT30, MAX17048)
static bool initializeMAX17048(void) {
  Wire.beginTransmission(MAX17048_I2C_ADDR);
  if (Wire.endTransmission() != 0) return false;
  return true;
}
static float readMAX17048Voltage(void) {
  Wire.beginTransmission(MAX17048_I2C_ADDR);
  Wire.write(0x02);  // VCELL register
  if (Wire.endTransmission(true) != 0) return 0.0f;
  if (Wire.requestFrom((uint8_t)MAX17048_I2C_ADDR, (uint8_t)2) != 2) return 0.0f;
  uint16_t raw = (Wire.read() << 8) | Wire.read();
  return (float)raw * 78.125f / 1000000.0f;  // 78.125uV per LSB
}
static float readMAX17048Percentage(void) {
  Wire.beginTransmission(MAX17048_I2C_ADDR);
  Wire.write(0x04);  // SOC register
  if (Wire.endTransmission(true) != 0) return 0.0f;
  if (Wire.requestFrom((uint8_t)MAX17048_I2C_ADDR, (uint8_t)2) != 2) return 0.0f;
  uint16_t raw = (Wire.read() << 8) | Wire.read();
  return (float)(raw >> 8) + (float)(raw & 0xFF) / 256.0f;
}
static void readBatteryStatus(void) {
  static int lastValidPercentage = 0;
  if (!useFuelGauge) {
    batteryPercentage = 0;
    oledStatus.batteryPercent = 0;
    return;
  }
  float v = readMAX17048Voltage();
  float pct = readMAX17048Percentage();
  if (v <= 0.0f || pct <= 0.0f) {
    batteryPercentage = lastValidPercentage;
  } else {
    batteryPercentage = (int)constrain(pct, 0.0f, 100.0f);
    lastValidPercentage = batteryPercentage;
  }
  oledStatus.batteryPercent = batteryPercentage;
}
// Phase 2b: OLED transmit status (legacy name)
static void oled_layout_transmit(const char* status) {
  oled_status(status, "", -1);
}

// Phase 2b: NVS and device identity
static uint64_t generateDeviceId(void) {
  uint8_t mac[6];
  esp_read_mac(mac, ESP_MAC_WIFI_STA);
  const char* vendor_salt = "DFR0975_CAM_NBIOT_V0_SALT_2024";
  String input = "";
  for (int i = 0; i < 6; i++) {
    char hex[3];
    snprintf(hex, sizeof(hex), "%02X", mac[i]);
    input += hex;
  }
  input += vendor_salt;
  uint8_t hash[32];
  mbedtls_sha256_context ctx;
  mbedtls_sha256_init(&ctx);
  mbedtls_sha256_starts(&ctx, 0);
  mbedtls_sha256_update(&ctx, (const unsigned char*)input.c_str(), input.length());
  mbedtls_sha256_finish(&ctx, hash);
  mbedtls_sha256_free(&ctx);
  uint64_t id = 0;
  for (int i = 0; i < 8; i++) {
    id = (id << 8) | hash[i];
  }
  return id;
}

static void generateMeasurementId(void) {
  uint8_t uuid_bytes[16];
  esp_fill_random(uuid_bytes, 16);
  uuid_bytes[6] = (uuid_bytes[6] & 0x0F) | 0x40;
  uuid_bytes[8] = (uuid_bytes[8] & 0x3F) | 0x80;
  snprintf(measurement_id, sizeof(measurement_id),
           "%02x%02x%02x%02x-%02x%02x-%02x%02x-%02x%02x-%02x%02x%02x%02x%02x%02x",
           uuid_bytes[0], uuid_bytes[1], uuid_bytes[2], uuid_bytes[3],
           uuid_bytes[4], uuid_bytes[5], uuid_bytes[6], uuid_bytes[7],
           uuid_bytes[8], uuid_bytes[9], uuid_bytes[10], uuid_bytes[11],
           uuid_bytes[12], uuid_bytes[13], uuid_bytes[14], uuid_bytes[15]);
}

static void initializeDeviceIdentity(void) {
  nvs_handle_t nvs_handle;
  esp_err_t err = nvs_flash_init();
  if (err == ESP_ERR_NVS_NO_FREE_PAGES || err == ESP_ERR_NVS_NEW_VERSION_FOUND) {
    nvs_flash_erase();
    err = nvs_flash_init();
  }
  if (err != ESP_OK) {
    Serial.printf("NVS init failed: %s\n", esp_err_to_name(err));
    return;
  }
  err = nvs_open("device_identity", NVS_READWRITE, &nvs_handle);
  if (err != ESP_OK) {
    Serial.printf("NVS open failed: %s\n", esp_err_to_name(err));
    return;
  }
  size_t required_size = sizeof(device_id);
  err = nvs_get_blob(nvs_handle, "device_id", &device_id, &required_size);
  if (err != ESP_OK) {
    device_id = generateDeviceId();
    Serial.printf("Generated new device ID: 0x%016llX\n", (unsigned long long)device_id);
    err = nvs_set_blob(nvs_handle, "device_id", &device_id, sizeof(device_id));
    if (err != ESP_OK) {
      Serial.printf("NVS set device_id failed: %s\n", esp_err_to_name(err));
    }
  } else {
    Serial.printf("Loaded device ID: 0x%016llX\n", (unsigned long long)device_id);
  }
  nvs_commit(nvs_handle);
  nvs_close(nvs_handle);
}

// ---- Telemetry persistence (NVS) ----
// Goal: read sensors -> store payload to NVS -> send via modem.
// If sending fails (network/modem), keep the last payload and retry next wake.
#define NVS_NAMESPACE_TELEMETRY "telemetry"
#define NVS_KEY_PENDING_ASCII   "pending_ascii"
#define NVS_KEY_PENDING_MID     "pending_mid"
#define NVS_KEY_PENDING_UPTIME  "pending_uptime"

static bool nvsSavePendingTelemetry(const String& asciiPayload, const char* mid, uint32_t uptimeMs) {
  nvs_handle_t h;
  if (nvs_open(NVS_NAMESPACE_TELEMETRY, NVS_READWRITE, &h) != ESP_OK) return false;
  esp_err_t e1 = nvs_set_str(h, NVS_KEY_PENDING_ASCII, asciiPayload.c_str());
  esp_err_t e2 = nvs_set_str(h, NVS_KEY_PENDING_MID, mid);
  esp_err_t e3 = nvs_set_u32(h, NVS_KEY_PENDING_UPTIME, uptimeMs);
  esp_err_t ec = nvs_commit(h);
  nvs_close(h);
  return (e1 == ESP_OK && e2 == ESP_OK && e3 == ESP_OK && ec == ESP_OK);
}

static bool nvsLoadPendingTelemetry(String& outAscii, String& outMid, uint32_t& outUptime) {
  outAscii = "";
  outMid = "";
  outUptime = 0;
  nvs_handle_t h;
  if (nvs_open(NVS_NAMESPACE_TELEMETRY, NVS_READONLY, &h) != ESP_OK) return false;

  size_t len = 0;
  if (nvs_get_str(h, NVS_KEY_PENDING_ASCII, nullptr, &len) != ESP_OK || len < 2) {
    nvs_close(h);
    return false;
  }
  char* buf = (char*)malloc(len);
  if (!buf) {
    nvs_close(h);
    return false;
  }
  if (nvs_get_str(h, NVS_KEY_PENDING_ASCII, buf, &len) != ESP_OK) {
    free(buf);
    nvs_close(h);
    return false;
  }
  outAscii = String(buf);
  free(buf);

  // mid (optional but expected)
  len = 0;
  if (nvs_get_str(h, NVS_KEY_PENDING_MID, nullptr, &len) == ESP_OK && len > 1) {
    char* mbuf = (char*)malloc(len);
    if (mbuf) {
      if (nvs_get_str(h, NVS_KEY_PENDING_MID, mbuf, &len) == ESP_OK) outMid = String(mbuf);
      free(mbuf);
    }
  }

  (void)nvs_get_u32(h, NVS_KEY_PENDING_UPTIME, &outUptime);
  nvs_close(h);
  return true;
}

static void nvsClearPendingTelemetry(void) {
  nvs_handle_t h;
  if (nvs_open(NVS_NAMESPACE_TELEMETRY, NVS_READWRITE, &h) != ESP_OK) return;
  nvs_erase_key(h, NVS_KEY_PENDING_ASCII);
  nvs_erase_key(h, NVS_KEY_PENDING_MID);
  nvs_erase_key(h, NVS_KEY_PENDING_UPTIME);
  nvs_commit(h);
  nvs_close(h);
}

static bool loadScl3300ZeroFromNVS(void) {
  nvs_handle_t h;
  if (nvs_open(NVS_NAMESPACE_SCL3300_CAL, NVS_READONLY, &h) != ESP_OK)
    return false;
  size_t len = sizeof(zeroAngX);
  bool ok = (nvs_get_blob(h, "zero_ang_x", &zeroAngX, &len) == ESP_OK);
  len = sizeof(zeroAngY);
  ok = ok && (nvs_get_blob(h, "zero_ang_y", &zeroAngY, &len) == ESP_OK);
  len = sizeof(zeroAngZ);
  ok = ok && (nvs_get_blob(h, "zero_ang_z", &zeroAngZ, &len) == ESP_OK);
  nvs_close(h);
  scl3300ZeroValid = ok;
  return ok;
}

static bool readScl3300Tilt(void) {
  static bool spiInclinometerInit = false;
  if (!spiInclinometerInit) {
    SPI.begin(SCL3300_SCK, SCL3300_MISO, SCL3300_MOSI, -1);
    if (!inclinometer.begin(SCL3300_CSB)) {
      scl3300DataValid = false;
      return false;
    }
    inclinometer.setMode(4);
    spiInclinometerInit = true;
  }

  if (!inclinometer.available()) {
    scl3300DataValid = false;
    return false;
  }
  double ax = inclinometer.getTiltLevelOffsetAngleX();
  double ay = inclinometer.getTiltLevelOffsetAngleY();
  double az = inclinometer.getTiltLevelOffsetAngleZ();
  double tc = inclinometer.getCalculatedTemperatureCelsius();
  if (scl3300ZeroValid) {
    lastTiltX = (float)(ax - (double)zeroAngX);
    lastTiltY = (float)(ay - (double)zeroAngY);
    lastTiltZ = (float)(az - (double)zeroAngZ);
  } else {
    lastTiltX = (float)ax;
    lastTiltY = (float)ay;
    lastTiltZ = (float)az;
  }
  lastTempC = (float)tc;
  scl3300DataValid = true;
  return true;
}

static String asciiToHex(const String& ascii) {
  String hex;
  hex.reserve(ascii.length() * 2);
  for (size_t i = 0; i < ascii.length(); i++) {
    char buffer[3];
    snprintf(buffer, sizeof(buffer), "%02X", (uint8_t)ascii[i]);
    hex += buffer;
  }
  return hex;
}

static String bufferToHex(const uint8_t* data, size_t length) {
  String hex;
  hex.reserve(length * 2);
  for (size_t i = 0; i < length; i++) {
    char tmp[3];
    snprintf(tmp, sizeof(tmp), "%02X", data[i]);
    hex += tmp;
  }
  return hex;
}

static String buildLineProtocolASCII(void) {
  String lineProtocol;
  lineProtocol.reserve(320);
  lineProtocol = "telemetry,device=esp32 ";
  lineProtocol += "bat=" + String(batteryPercentage) + ",";
  lineProtocol += "sig1=" + String(lastSig1V, 3) + ",";
  lineProtocol += "sig3=" + String(lastSig3V, 3) + ",";
  lineProtocol += "sig1_mm=" + String(CALIBRATION_K_SIG1 * lastSig1V, 3) + ",";
  lineProtocol += "sig3_mm=" + String(CALIBRATION_K_SIG3 * lastSig3V, 3) + ",";
  float tx = scl3300DataValid ? lastTiltX : 999.0f;
  float ty = scl3300DataValid ? lastTiltY : 999.0f;
  float tz = scl3300DataValid ? lastTiltZ : 999.0f;
  float tc = scl3300DataValid ? lastTempC : 999.0f;
  lineProtocol += "tilt_x=" + String(tx, 3) + ",";
  lineProtocol += "tilt_y=" + String(ty, 3) + ",";
  lineProtocol += "tilt_z=" + String(tz, 3) + ",";
  lineProtocol += "temp_c=" + String(tc, 1) + ",";

  // GNSS (latest fix since wake). Keep fields present even when invalid.
  lineProtocol += "gnss_valid=" + String(g_gnssLastFix.valid ? 1 : 0) + ",";
  if (g_gnssLastFix.valid) {
    lineProtocol += "gnss_lat=" + String(g_gnssLastFix.lat_deg, 7) + ",";
    lineProtocol += "gnss_lon=" + String(g_gnssLastFix.lon_deg, 7) + ",";
    lineProtocol += "gnss_alt_m=" + String(g_gnssLastFix.altitude_m, 2) + ",";
    lineProtocol += "gnss_sats=" + String(g_gnssLastFix.sats_used) + ",";
    lineProtocol += "gnss_hdop=" + String(g_gnssLastFix.hdop, 2) + ",";
    lineProtocol += "gnss_spd_kn=" + String(g_gnssLastFix.speed_knots, 2) + ",";
    lineProtocol += "gnss_course=" + String(g_gnssLastFix.course_deg, 1) + ",";
  } else {
    lineProtocol += "gnss_lat=999,";
    lineProtocol += "gnss_lon=999,";
    lineProtocol += "gnss_alt_m=999,";
    lineProtocol += "gnss_sats=0,";
    lineProtocol += "gnss_hdop=999,";
    lineProtocol += "gnss_spd_kn=0,";
    lineProtocol += "gnss_course=0,";
  }

  lineProtocol += "ts=" + String(millis()) + ",";
  lineProtocol += "mid=\"" + String(measurement_id) + "\",";
  lineProtocol += "did=" + String((unsigned long long)device_id, HEX);
  return lineProtocol;
}

// TCP receive: poll for incoming data using AT+QIRD
static bool receiveFromTCP(int connectID, String& outData, unsigned long timeoutMs) {
  unsigned long start = millis();
  outData = "";
  while (millis() - start < timeoutMs) {
    String readCmd = "AT+QIRD=" + String(connectID) + "," + String(TCP_RECV_BUFFER_SIZE);
    String response = sendATCommand(readCmd, 2000);
    int qirdPos = response.indexOf("+QIRD:");
    if (qirdPos != -1) {
      int colonPos = response.indexOf(':', qirdPos);
      int crPos = response.indexOf('\r', colonPos);
      if (crPos == -1) crPos = response.indexOf('\n', colonPos);
      String lenStr = (crPos > colonPos) ? response.substring(colonPos + 1, crPos) : response.substring(colonPos + 1);
      lenStr.trim();
      int dataLen = lenStr.toInt();
      if (dataLen > 0) {
        int dataStart = response.indexOf('\n', qirdPos);
        if (dataStart != -1) {
          outData = response.substring(dataStart + 1);
          outData.trim();
          int okPos = outData.lastIndexOf("OK");
          if (okPos > 0) outData = outData.substring(0, okPos);
          outData.trim();
        }
        return true;
      }
    }
    delay(TCP_RECV_POLL_MS);
  }
  return false;
}

// Parse JSON command from server and apply it
static void parseAndApplyCommand(const String& jsonData) {
  JsonDocument doc;
  DeserializationError err = deserializeJson(doc, jsonData);
  if (err) {
    Serial.printf("JSON parse error: %s\n", err.c_str());
    oled_status("CMD Parse", "Error", -1);
    return;
  }
  const char* cmd = doc["cmd"] | "";
  if (strcmp(cmd, "set_sleep") == 0) {
    int newSleep = doc["value"] | DEFAULT_SLEEP_TIME;
    customSleepDuration = newSleep;
    Serial.printf("Command: set_sleep=%d\n", newSleep);
    char msg[24];
    snprintf(msg, sizeof(msg), "sleep=%d s", newSleep);
    oled_status("CMD Received", msg, -1);
    delay(2000);
  } else if (strcmp(cmd, "ack") == 0) {
    Serial.println("Command: ack (no change)");
    oled_status("CMD Received", "ACK", -1);
    delay(1000);
  } else {
    Serial.printf("Unknown command: %s\n", cmd);
    oled_status("CMD Unknown", cmd, -1);
    delay(1000);
  }
}

static bool sendTelemetryOverTCP(const String& telemetryAscii, const char* midForHeader) {
  Serial.println("sendTelemetryOverTCP() starting...");
  oled_status("Starting TCP...", "", 0);
  Serial.printf("Measurement ID: %s\n", midForHeader);

  if (!moduleInitialized) {
    oled_layout_transmit("Init module...");
    initializeModule();
  }
  oled_layout_transmit("Open TCP conn...");
  int contextID = 1;
  int connectID = 0;
  int accessMode = 1;
  String openCmd = String("AT+QIOPEN=") + String(contextID) + "," + String(connectID) +
                   ",\"TCP\",\"" + SERVER_IP + "\"," + String(TCP_PORT) + ",0," + String(accessMode);
  String response = sendATCommand(openCmd, 10000);
  if (response.indexOf("OK") == -1) {
    Serial.println("Failed to issue QIOPEN!");
    oled_layout_transmit("TCP OPEN ERR");
    return false;
  }
  if (!waitForQIOPEN(connectID, 60000, response)) {
    oled_layout_transmit("TCP TIMEOUT");
    return false;
  }
  Serial.println("TCP connection opened.");
  oled_status("TCP Connected", "", 5);

  oled_status("Sending telemetry", "", 10);
  String lineProtocolHex = asciiToHex(telemetryAscii);
  String header = "CORRELATION_HEADER\n";
  header += "app:structural-sensor\n";
  header += "device_id:" + String((unsigned long long)device_id, HEX) + "\n";
  header += "measurement_id:" + String(midForHeader) + "\n";
  header += "timestamp:" + String(millis()) + "\n";
  header += "telemetry:" + lineProtocolHex + "\n";
  header += "END_HEADER\n";
  String headerHex = asciiToHex(header);
  String headerCmd = String("AT+QISENDEX=") + String(connectID) + "," + String(headerHex.length() / 2) + ",\"" + headerHex + "\"";
  String headerResponse = sendATCommand(headerCmd, 5000);
  if (!waitForSendResult(10000, headerResponse)) {
    Serial.println("Header SEND FAIL");
    oled_status("TELEMETRY FAIL", "", -1);
    sendATCommand("AT+QICLOSE=" + String(connectID), 3000);
    return false;
  }
  Serial.println("Telemetry sent.");
  delay(500);

  if (waitForServerResponse) {
    oled_status("Waiting for", "server...", -1);
    String serverResponse;
    if (receiveFromTCP(connectID, serverResponse, TCP_RECV_TIMEOUT_MS)) {
      Serial.println("Server response: " + serverResponse);
      parseAndApplyCommand(serverResponse);
    } else {
      Serial.println("No response from server (timeout)");
      oled_status("No server", "response", -1);
      delay(1000);
    }
  } else {
    Serial.println("Skipping server response wait (power save)");
  }

  oled_status("Closing", "", 98);
  sendATCommand("AT+QICLOSE=" + String(connectID), 3000);
  oled_status("TX Complete!", "", 100);
  return true;
}

// Phase 2b: full runMainJob
static void runMainJob(void) {
  if (isCycleTimeoutExceeded()) {
    Serial.println("SAFETY: runMainJob aborted - global timeout exceeded");
    enterSleepMode();
    return;
  }
  readBatteryStatus();
  Serial.printf("Battery=%d%%\n", batteryPercentage);
  Serial.println("Starting main job - BC95 modem already initialized.");
  initI2CBusOnce();

  // GNSS: read on every wake, but keep only the latest fix since wake.
  // NOTE: since GNSS is power-cycled by LD_SWCH_1, this is a cold-start each wake.
  oled_status("GNSS...", "acquire", 0);
  GnssFix fix;
  bool gotFix = gnssReadLatestFixSinceWake(fix, GNSS_ACQUIRE_TIMEOUT_MS);
  g_gnssLastFix = fix;
  if (gotFix) {
    Serial.printf("[GNSS] Fix: lat=%.7f lon=%.7f alt=%.2fm sats=%d hdop=%.2f\n",
                  g_gnssLastFix.lat_deg, g_gnssLastFix.lon_deg, g_gnssLastFix.altitude_m,
                  g_gnssLastFix.sats_used, g_gnssLastFix.hdop);
    oled_status("GNSS", "OK", 5);
  } else {
    Serial.println("[GNSS] No valid fix within timeout");
    oled_status("GNSS", "NO FIX", 5);
  }

  initializeModule();

  if (ads1115_initialized) {
    float sig1V, sig3V;
    if (readADS1115Signals(sig1V, sig3V)) {
      lastSig1V = sig1V;
      lastSig3V = sig3V;
      Serial.printf("SIG1=%.3fmm SIG3=%.3fmm\n",
                    CALIBRATION_K_SIG1 * sig1V, CALIBRATION_K_SIG3 * sig3V);
    } else {
      Serial.println("[WARN] ADS read failed this cycle; keeping last values");
    }
  } else {
    Serial.println("[WARN] ADS not initialized; skipping signal read");
  }

  static bool scl3300ZeroLoaded = false;
  if (!scl3300ZeroLoaded) {
    loadScl3300ZeroFromNVS();
    scl3300ZeroLoaded = true;
  }
  if (readScl3300Tilt()) {
    Serial.printf("Tilt X=%.3f Y=%.3f Z=%.3f T=%.1f C\n", lastTiltX, lastTiltY, lastTiltZ, lastTempC);
  } else {
    Serial.println("SCL3300 read failed (tilt/temp will be 999 in telemetry)");
  }

  updateOledSignalFromCSQ();
  int netHour = -1, netMin = -1;
  String rawClock;
  if (queryNetworkTime(netHour, netMin, rawClock)) {
    oledStatus.networkHour = netHour;
    oledStatus.networkMinute = netMin;
  }
  oled_update();

  // ---- Persist + send telemetry ----
  // 1) If something is pending in NVS, try to send it first.
  // Per requirement: keep ONLY the last pending item. So if this send fails,
  // we will overwrite the pending item with the new measurement from this wake.
  String pendingAscii, pendingMid;
  uint32_t pendingUptime = 0;
  bool hasPending = nvsLoadPendingTelemetry(pendingAscii, pendingMid, pendingUptime);
  if (hasPending) {
    Serial.printf("Pending telemetry found in NVS (mid=%s, uptime=%u). Will try to send first.\n",
                  pendingMid.c_str(), (unsigned)pendingUptime);
    oled_layout_transmit("TX pending...");
    bool ok = sendTelemetryOverTCP(pendingAscii, pendingMid.c_str());
    if (ok) {
      Serial.println("Pending telemetry transmitted successfully");
      nvsClearPendingTelemetry();
      oled_layout_transmit("TX OK");
    } else {
      Serial.println("WARNING: Pending telemetry TX failed (will be replaced by newest reading)");
      oled_layout_transmit("TX FAIL");
      // continue; we'll generate a new MID and overwrite pending below
    }
  }

  // 2) Readings from this cycle → generate new MID, build payload, save to NVS.
  generateMeasurementId();
  Serial.printf("New measurement ID: %s\n", measurement_id);
  String telemetryAscii = buildLineProtocolASCII();
  if (!nvsSavePendingTelemetry(telemetryAscii, measurement_id, (uint32_t)millis())) {
    Serial.println("WARNING: Failed to persist telemetry to NVS (risk of data loss if TX fails)");
  }

  // 3) Send it.
  oled_layout_transmit("Send telemetry...");
  bool sendSuccess = sendTelemetryOverTCP(telemetryAscii, measurement_id);
  if (sendSuccess) {
    Serial.println("Telemetry transmitted successfully");
    nvsClearPendingTelemetry();
    oled_layout_transmit("TX OK");
  } else {
    Serial.println("WARNING: Telemetry transmission FAILED (kept pending in NVS)");
    oled_layout_transmit("TX FAIL");
  }
  delay(2000);
  enterSleepMode();
}

void setup() {
  WRITE_PERI_REG(RTC_CNTL_BROWN_OUT_REG, 0);

  pinMode(LD_SWCH_1, OUTPUT);
  digitalWrite(LD_SWCH_1, HIGH);
  pinMode(LD_SWCH_2, OUTPUT);
  digitalWrite(LD_SWCH_2, HIGH);
  // Give peripherals time to power up (ADS1115 + OLED can be sensitive right after rail enable)
  delay(800);

  Serial.begin(115200);
  delay(500);
  unsigned long t0 = millis();
  while (!Serial && (millis() - t0 < 3000)) {
    delay(10);
  }

#ifdef CALIBRATION_MODE
  Serial.println("=== CALIBRATION MODE ===");
  i2cBusRecover();
  Wire.setPins(I2C_SDA_GPIO, I2C_SCL_GPIO);
  if (!initADS1115()) {
    Serial.println("ADS1115 init failed. Halting.");
    while (1) delay(1000);
  }
  Wire.setClock(I2C_CLOCK_HZ);
  i2c_bus_initialized = true;
  Serial.printf("k_SIG1=%.3f k_SIG3=%.3f (displacement = k * voltage)\n",
               (float)CALIBRATION_K_SIG1, (float)CALIBRATION_K_SIG3);
  Serial.println("Reading every 1s. SIG1(V) SIG3(V) | SIG1(mm) SIG3(mm)");
#else
  esp_reset_reason_t resetReason = esp_reset_reason();
  esp_sleep_wakeup_cause_t wakeupCause = esp_sleep_get_wakeup_cause();
  if (resetReason == ESP_RST_POWERON) {
    Serial.println("=== COLD BOOT ===");
    showOLED = true;
  } else if (wakeupCause == ESP_SLEEP_WAKEUP_TIMER || wakeupCause == ESP_SLEEP_WAKEUP_EXT0 || wakeupCause == ESP_SLEEP_WAKEUP_EXT1) {
    Serial.println("=== DEEP SLEEP WAKEUP ===");
    customSleepDuration = DEFAULT_SLEEP_TIME;
    // Power-saving requirement: do not use OLED after deep sleep wake.
    showOLED = false;
  } else {
    Serial.println("=== WARM RESET ===");
    showOLED = true;
  }
  heap_caps_malloc_extmem_enable(100000);

  // ---- I2C + ADS1115 bring-up ----
  // We explicitly bring up Wire first, then init ADS with retries.
  // This is more robust than relying on library internals when the bus is recovering from SDA-stuck-low.
  i2cBusRecover();
  Wire.end();
  delay(10);
  // Ensure pullups even if external pullups are weak/missing.
  pinMode(I2C_SDA_GPIO, INPUT_PULLUP);
  pinMode(I2C_SCL_GPIO, INPUT_PULLUP);
  delay(5);
  Wire.begin(I2C_SDA_GPIO, I2C_SCL_GPIO);
  Wire.setClock(I2C_CLOCK_HZ);
  Wire.setTimeOut(100);
  i2c_bus_initialized = true;

  ads.setGain(GAIN_TWO);        // 2x gain +/- 2.048V
  ads.setDataRate(RATE_ADS1115_128SPS);

  bool adsOk = false;
  for (int attempt = 1; attempt <= 5 && !adsOk; attempt++) {
    delay(20);
    if (ads1115InitLowLevel()) {
      adsOk = true;
      break;
    }
    Serial.printf("[WARN] ADS1115 init attempt %d/5 failed (low-level).\n", attempt);
    i2cQuickProbe();
    i2cBusRecover();
    delay(20);
    Wire.end();
    delay(10);
    Wire.begin(I2C_SDA_GPIO, I2C_SCL_GPIO);
    Wire.setClock(I2C_CLOCK_HZ);
    Wire.setTimeOut(100);
    delay(10);
  }

  if (!adsOk) {
    Serial.println("Failed to initialize ADS after retries.");
    i2cScan();
    ads1115_initialized = false; // keep system alive
  } else {
    ads1115_initialized = true;
    Serial.printf("[DBG] ADS1115 OK (low-level), Wire clock=%lu Hz\n", (unsigned long)Wire.getClock());
  }

  if (showOLED) {
    Serial.printf("Initializing SSD1315 OLED (I2C SDA: GPIO%d, SCL: GPIO%d)...\n", I2C_SDA_GPIO, I2C_SCL_GPIO);
    if (!u8g2.begin()) {
      Serial.println("ERROR: OLED display initialization failed!");
    } else {
      // IMPORTANT: force OLED to use the same bus speed as the rest of I2C.
      // U8g2 defaults to 400kHz on some targets; switching clocks back/forth was causing ADS1115 flakiness.
      u8g2.setBusClock(I2C_CLOCK_HZ);
      Wire.setClock(I2C_CLOCK_HZ);

      Serial.println("OLED display initialized successfully!");
      oled_splash();
      delay(2000);
    }
    oled_status("Starting...", "Init done", 0);
  } else {
    Serial.println("OLED disabled on deep sleep wake (power save)");
  }

  if (useFuelGauge) {
    if (initializeMAX17048()) {
      Serial.println("MAX17048 OK");
    } else {
      Serial.println("MAX17048 init failed");
    }
  }

  // Phase 2b: BC95 modem init
  Serial.printf("Initializing BC95 modem (RX: GPIO%d, TX: GPIO%d)...\n", BC95_RX_PIN, BC95_TX_PIN);
  bc95_modem.begin(9600, SERIAL_8N1, BC95_RX_PIN, BC95_TX_PIN);
  if (resetReason == ESP_RST_POWERON) {
    if (!waitForModuleBoot(30, 500)) {
      Serial.println("WARNING: NB-IoT module may not be fully booted");
    }
  } else if (wakeupCause == ESP_SLEEP_WAKEUP_TIMER || wakeupCause == ESP_SLEEP_WAKEUP_EXT0 || wakeupCause == ESP_SLEEP_WAKEUP_EXT1) {
    if (usePSM) {
      wakeModuleFromPSM();
    } else {
      delay(500);
    }
  } else {
    delay(500);
  }
  Serial.println("BC95 modem serial initialized.");

  initializeDeviceIdentity();

  s_serialMutex = xSemaphoreCreateMutex();
  if (s_serialMutex != NULL) {
    Serial.println("=== ESP32-S3 NB-SLPIS starting ===");
  }

  cycleStartTime = millis();
  runMainJob();
#endif
}

void loop() {
#ifdef CALIBRATION_MODE
  float sig1V, sig3V;
  if (readADS1115Signals(sig1V, sig3V)) {
    float d1 = CALIBRATION_K_SIG1 * sig1V;
    float d3 = CALIBRATION_K_SIG3 * sig3V;
    Serial.printf("%.6f %.6f | %.3f %.3f\n", sig1V, sig3V, d1, d3);
  }
  delay(1000);
#else
  vTaskDelay(portMAX_DELAY);
#endif
}
