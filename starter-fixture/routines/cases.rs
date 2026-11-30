//! The CI fixture's test cases, which `just emulate` runs under QEMU in
//! place of the starter's.

use core::fmt::Arguments;

#[path = "cases/add_wrapping.rs"]
mod add_wrapping;

/// Run every routine's cases, reporting each line through `print`. A failed
/// case panics.
pub fn run(mut print: impl FnMut(Arguments<'_>)) {
    add_wrapping::run(&mut print);
}
