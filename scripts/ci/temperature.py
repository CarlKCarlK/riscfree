"""Record the laptop's Windows ACPI CPU thermal zone during remote CI."""

from base64 import b64encode
from contextlib import contextmanager
from datetime import datetime
from pathlib import Path
from statistics import fmean
import subprocess
from threading import Event, Thread
import time


POWERSHELL = "/mnt/c/Windows/System32/WindowsPowerShell/v1.0/powershell.exe"
ZONE = r"ACPI\ThermalZone\CPUZ_0"
INTERVAL_SECONDS = 10
LIMIT_CELSIUS = 95
LIMIT_SECONDS = 30
QUERY_TIMEOUT = 5
QUERY = rf"""
$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'
$zone = @(Get-CimInstance -Namespace root/wmi -ClassName MSAcpi_ThermalZoneTemperature |
    Where-Object {{ $_.InstanceName -eq '{ZONE}' -and $_.Active }})
if ($zone.Count -ne 1) {{ throw 'Expected one active ACPI CPUZ sensor' }}
$zone[0].CurrentTemperature
"""


def read_celsius():
    command = b64encode(QUERY.encode("utf-16-le")).decode("ascii")
    reading = subprocess.check_output(
        [POWERSHELL, "-NoProfile", "-NonInteractive", "-EncodedCommand", command],
        stdin=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, timeout=QUERY_TIMEOUT,
    )
    tenths_kelvin = int(reading.strip())
    if tenths_kelvin <= 0:
        raise ValueError("ACPI CPUZ returned an invalid temperature")
    return tenths_kelvin / 10 - 273.15


class HeatLimit:
    def __init__(self):
        self.reason = Event()
        self.ready = Event()
        self.message = None
        self.last_sample = None
        self.hot_since = None

    def record(self, timestamp, celsius):
        if celsius is None:
            self.hot_since = None
            if self.last_sample is None or timestamp - self.last_sample >= LIMIT_SECONDS:
                self.trip("Windows CPUZ temperature is unavailable")
        else:
            self.last_sample = timestamp
            if celsius <= LIMIT_CELSIUS:
                self.hot_since = None
            elif self.hot_since is None:
                self.hot_since = timestamp
            elif timestamp - self.hot_since >= LIMIT_SECONDS:
                self.trip(f"Windows CPUZ stayed above {LIMIT_CELSIUS} C for {LIMIT_SECONDS} seconds")
        self.ready.set()

    def check_freshness(self, now):
        # Also catches a sampler that died before it could report an error.
        if self.last_sample is None or now - self.last_sample >= LIMIT_SECONDS + QUERY_TIMEOUT:
            self.trip("Windows CPUZ temperature is unavailable")

    def trip(self, message):
        if not self.reason.is_set():
            self.message = message
            self.reason.set()


def sample(output, stop, readings, limit):
    deadline = time.monotonic()
    while not stop.is_set():
        timestamp = datetime.now().astimezone().isoformat(timespec="seconds")
        try:
            celsius = read_celsius()
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            print(f"{timestamp}\t{ZONE}\t\t{type(error).__name__}", file=output, flush=True)
            limit.record(deadline, None)
        else:
            readings.append(celsius)
            print(f"{timestamp}\t{ZONE}\t{celsius:.2f}\tOK", file=output, flush=True)
            limit.record(deadline, celsius)
        deadline += INTERVAL_SECONDS
        stop.wait(max(0, deadline - time.monotonic()))


@contextmanager
def record_temperature(run_id):
    logs = Path.home() / "deldir/riscfree-starter-local-ci"
    logs.mkdir(parents=True, exist_ok=True)
    destination = logs / f"temperature-{run_id}.tsv"
    stop = Event()
    limit = HeatLimit()
    readings = []
    with destination.open("w") as output:
        print("timestamp\tzone\tcelsius\tstatus", file=output, flush=True)
        observer = Thread(target=sample, args=(output, stop, readings, limit))
        observer.start()
        try:
            print(f"ACPI CPUZ temperature log: {destination}", flush=True)
            if not limit.ready.wait(QUERY_TIMEOUT + 1):
                limit.trip("Windows CPUZ temperature did not respond")
            yield limit
        finally:
            stop.set()
            observer.join()
            if readings:
                print(f"ACPI CPUZ: peak {max(readings):.2f} C, average {fmean(readings):.2f} C "
                      f"from {len(readings)} samples", flush=True)
            else:
                print(f"ACPI CPUZ: no temperature samples. See {destination}", flush=True)
