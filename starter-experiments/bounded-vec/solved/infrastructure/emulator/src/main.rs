//! Run the verified routines' test cases under QEMU and report the results.

#![no_std]
#![no_main]

// The test cases that `cargo test` also runs.
#[path = "../../../tests/integration.rs"]
mod cases;
mod runtime;

fn main() {
    // A separate build per element type runs each intentional panic case,
    // which ends at the canonical trap in the panic handler.
    match option_env!("BOUNDED_VEC_PANIC_CASE") {
        None => cases::run(runtime::println),
        Some("u32") => cases::panic_u32(),
        Some("pair") => cases::panic_pair(),
        Some(_) => panic!("unknown BoundedVec test mode"),
    }
}
