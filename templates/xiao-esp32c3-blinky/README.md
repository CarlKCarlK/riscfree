# Seeed Studio XIAO ESP32-C3 blinky

This standalone Rust firmware drives D10 (GPIO10) high for one second and low
for one second. It prints each transition through the board's USB serial port
at 115200 baud.

The XIAO ESP32-C3 requires an external LED. Connect D10 through a 150–330 Ω
resistor to the LED anode (long lead), then connect the cathode (short lead)
to GND. See [Seeed Studio's wiring guide][seeed] for the pinout.

Install Rustup, just, and espflash 4.5.0. Connect the board with a USB
data cable. In WSL, attach the board to Linux first. Use `hey attach-esp`
if the global just recipe is installed.

From this template directory:

```sh
just run
```

Use `just build` to build without flashing and `just check` to type-check.
If several boards are attached, set `ESPFLASH_PORT` to the board's serial
port before running `just run`.

The monitor should show alternating `D10 high` and `D10 low` lines once a
second. If espflash cannot connect, hold BOOT, press and release RESET, then
release BOOT and retry with the port that appears.

The template uses `riscv32imc-unknown-none-elf`, the target esp-hal requires
for the ESP32-C3. The blinky firmware is outside riscfree's formal proofs.

To start a new project, copy this directory (including `.cargo`) and the
repository's license files. If you rename the package in `Cargo.toml`,
run `cargo generate-lockfile` once to update `Cargo.lock`.

[seeed]: https://wiki.seeedstudio.com/XIAO_ESP32C3_Getting_Started/
