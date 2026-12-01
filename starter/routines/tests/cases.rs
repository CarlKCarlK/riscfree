//! Run the routines' test cases natively, with ordinary `cargo test` (`just test`).
//!
//! The cases are the same file that the QEMU harness runs (`../cases.rs`), and
//! they call the same Rust functions, here compiled for this computer rather
//! than for RISC-V. Passing tests are not a proof; `just prove` checks the
//! linked RISC-V machine code.

#[path = "../cases.rs"]
mod cases;

// Link the `routines` library, which defines the functions that the cases
// declare as `extern "C"`.
use routines as _;

#[test]
fn cases_pass() {
    cases::run(|line| println!("{line}"));
}
