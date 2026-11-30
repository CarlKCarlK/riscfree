//! Run the verified routines' test cases under QEMU and report the results.

#![no_std]
#![no_main]

// The test cases, which live next to the routines.
#[path = "../../../routines/cases.rs"]
mod cases;
mod runtime;

fn main() {
    cases::run(runtime::println);
}
