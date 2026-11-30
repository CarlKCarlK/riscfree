//! The test cases of every routine, which `just emulate` runs under QEMU.
//!
//! Each routine's cases are in a file under `cases/`, declared below and
//! called from `run`. The QEMU harness calls only `run`, so it needs no
//! changes.

use core::fmt::Arguments;

#[path = "cases/popcount128.rs"]
mod popcount128;

/// Run every routine's cases, reporting each line through `print`. A failed
/// case panics.
pub fn run(mut print: impl FnMut(Arguments<'_>)) {
    popcount128::run(&mut print);
}
