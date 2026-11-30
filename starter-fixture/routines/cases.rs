//! The test cases of every verified routine, which both the QEMU harness and
//! the ESP32-C3 firmware run.
//!
//! Add a file under `cases/` for each new routine, declare it below, and call
//! it from `run`. The harnesses call only `run`, so they need no changes.

use core::fmt::Arguments;

#[path = "cases/add_wrapping.rs"]
mod add_wrapping;

/// Run every routine's cases, reporting each line through `print`. A failed
/// case panics.
pub fn run(mut print: impl FnMut(Arguments<'_>)) {
    add_wrapping::run(&mut print);
}
