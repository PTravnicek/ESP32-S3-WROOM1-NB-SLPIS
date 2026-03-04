/**
 * SCL3300-D01 Inclinometer Calibration Sketch
 *
 * Murata SCL3300 3-axis inclinometer - continuous inclination output to Serial.
 * Press 'z' to save current tilt as zero (stored in NVS). Press 'c' to clear.
 * Pin mapping: MISO=16, MOSI=15, SCK=17, CSB=18, VDD=3.3V
 *
 * Uses DavidArmstrong/SCL3300 library.
 */

#include <Arduino.h>
#include <SPI.h>
#include <SCL3300.h>
#include "nvs_flash.h"
#include "nvs.h"

#define NVS_NAMESPACE_SCL3300_CAL "scl3300_cal"
#define NUM_AVG_READINGS 8

// SCL3300 SPI pins (ESP32-S3)
#define SCL3300_SCK  17
#define SCL3300_MISO 16
#define SCL3300_MOSI 15
#define SCL3300_CSB  18

#define PRINT_INTERVAL_MS 250

SCL3300 inclinometer;
unsigned long lastPrintTime = 0;

void setup() {
  Serial.begin(115200);
  delay(500);
  Serial.println("\nSCL3300 Calibration - Inclination Output");
  Serial.println("----------------------------------------");

  // Configure SPI with custom pins before SCL3300 init
  // Order: SCK, MISO, MOSI, SS (-1 = library controls CS)
  SPI.begin(SCL3300_SCK, SCL3300_MISO, SCL3300_MOSI, -1);

  if (!inclinometer.begin(SCL3300_CSB)) {
    Serial.println("ERROR: SCL3300 init failed. Check wiring and power.");
    Serial.println("  MISO=16, MOSI=15, SCK=17, CSB=18, VDD=3.3V");
    while (1) {
      delay(1000);
    }
  }

  inclinometer.setMode(4);  // Inclination mode (default, low noise)

  if (!inclinometer.isConnected()) {
    Serial.println("ERROR: SCL3300 not responding (WHOAMI check failed).");
    while (1) {
      delay(1000);
    }
  }

  unsigned long serialNum = inclinometer.getSerialNumber();
  Serial.printf("Serial: 0x%08lX\n", serialNum);
  Serial.println("Mode: 4 (Inclination)");
  Serial.println("Press 'z' to save zero, 'c' to clear calibration");
  Serial.println("---");

  esp_err_t err = nvs_flash_init();
  if (err == ESP_ERR_NVS_NO_FREE_PAGES || err == ESP_ERR_NVS_NEW_VERSION_FOUND) {
    nvs_flash_erase();
    err = nvs_flash_init();
  }
  if (err != ESP_OK) {
    Serial.printf("NVS init failed: %s (save zero will fail)\n", esp_err_to_name(err));
  }
}

static void saveZeroToNVS(double angX, double angY, double angZ, double tempC) {
  nvs_handle_t h;
  if (nvs_open(NVS_NAMESPACE_SCL3300_CAL, NVS_READWRITE, &h) != ESP_OK) {
    Serial.println("NVS open failed - cannot save zero");
    return;
  }
  float vx = (float)angX, vy = (float)angY, vz = (float)angZ, vt = (float)tempC;
  nvs_set_blob(h, "zero_ang_x", &vx, sizeof(vx));
  nvs_set_blob(h, "zero_ang_y", &vy, sizeof(vy));
  nvs_set_blob(h, "zero_ang_z", &vz, sizeof(vz));
  nvs_set_blob(h, "zero_temp", &vt, sizeof(vt));
  nvs_commit(h);
  nvs_close(h);
  Serial.printf("Saved as zero: X=%+.2f Y=%+.2f Z=%+.2f T=%.1f\n", angX, angY, angZ, tempC);
}

static void clearCalibrationNVS(void) {
  nvs_handle_t h;
  if (nvs_open(NVS_NAMESPACE_SCL3300_CAL, NVS_READWRITE, &h) != ESP_OK) {
    Serial.println("NVS open failed - cannot clear");
    return;
  }
  nvs_erase_key(h, "zero_ang_x");
  nvs_erase_key(h, "zero_ang_y");
  nvs_erase_key(h, "zero_ang_z");
  nvs_erase_key(h, "zero_temp");
  nvs_commit(h);
  nvs_close(h);
  Serial.println("Calibration cleared.");
}

void loop() {
  if (Serial.available()) {
    char cmd = (char)Serial.read();
    if (cmd == 'z' || cmd == 's') {
      Serial.println("Averaging readings for zero...");
      double sumX = 0, sumY = 0, sumZ = 0, sumT = 0;
      int n = 0;
      for (int i = 0; i < NUM_AVG_READINGS * 4; i++) {
        if (inclinometer.available()) {
          sumX += inclinometer.getTiltLevelOffsetAngleX();
          sumY += inclinometer.getTiltLevelOffsetAngleY();
          sumZ += inclinometer.getTiltLevelOffsetAngleZ();
          sumT += inclinometer.getCalculatedTemperatureCelsius();
          n++;
          if (n >= NUM_AVG_READINGS) break;
        }
        delay(50);
      }
      if (n > 0) {
        saveZeroToNVS(sumX / n, sumY / n, sumZ / n, sumT / n);
      } else {
        Serial.println("No valid readings - save skipped");
      }
    } else if (cmd == 'c') {
      clearCalibrationNVS();
    }
  }

  if (inclinometer.available()) {
    unsigned long now = millis();
    if (now - lastPrintTime >= PRINT_INTERVAL_MS) {
      lastPrintTime = now;

      double angX = inclinometer.getTiltLevelOffsetAngleX();
      double angY = inclinometer.getTiltLevelOffsetAngleY();
      double angZ = inclinometer.getTiltLevelOffsetAngleZ();
      double tempC = inclinometer.getCalculatedTemperatureCelsius();

      Serial.printf("ANG_X: %+6.2f°  ANG_Y: %+6.2f°  ANG_Z: %+6.2f°  T: %.1f°C\n",
                    angX, angY, angZ, tempC);
    }
  } else {
    inclinometer.reset();
    Serial.println("WARN: Sensor error, resetting...");
    delay(100);
  }
}
