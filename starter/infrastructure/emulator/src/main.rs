//! Run the verified routines' test cases under QEMU and report the results.

#![no_std]
#![no_main]

// The test cases that `cargo test` also runs.
#[path = "../../../tests/integration.rs"]
mod cases;
mod runtime;

fn main() {
    cases::run(runtime::println);
}
