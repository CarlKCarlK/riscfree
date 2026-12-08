//! The test cases of every routine in `src/lib.rs`.
//!
//! `cargo test` (`just test`) runs them natively, on this computer. The QEMU
//! harness (`just emulate`) includes this same file as a module and runs them
//! on the linked RISC-V machine code, so the lines marked for tests only are
//! left out there. Both use the library's own types and functions. Passing
//! tests are not a proof; `just prove` checks the linked machine code against
//! the Lean proofs.
//!
//! For a new routine, add a function with its cases and call it from `run`.

use core::{fmt::Arguments, hint::black_box, mem::MaybeUninit};
use riscfree_starter::{BoundedVec, Status};

/// No case is expected to panic.
pub const PANIC_USES_TRAP: bool = false;

/// Run every routine's cases, reporting each line through `print`. A failed
/// case panics.
pub fn run(mut print: impl FnMut(Arguments<'_>)) {
    bounded_vec_cases();
    print(format_args!("BoundedVec PASS"));
}

fn bounded_vec_cases() {
    // The library is compiled separately and its exported methods are not
    // inlined, so these calls run the named compiled routines. `black_box`
    // hides the arguments, so nothing is evaluated at build time.
    let mut storage = [MaybeUninit::uninit(); 3];
    let mut vec = BoundedVec::new(black_box(&mut storage));
    assert_eq!(vec.insert(black_box(0), 10), Status::Success as u32); // [10]
    assert_eq!(vec.insert(black_box(1), 30), Status::Success as u32); // [10, 30]
    assert_eq!(vec.insert(black_box(1), 20), Status::Success as u32); // [10, 20, 30]: now full
    assert_eq!(vec.insert(black_box(1), 40), Status::Full as u32);
    // An invalid index takes precedence over a full vector.
    assert_eq!(vec.insert(black_box(4), 40), Status::InvalidIndex as u32);

    // The vector's borrow has ended, so its storage can be read.
    // SAFETY: The three insertions initialized all three slots.
    let contents = storage.map(|slot| unsafe { slot.assume_init() });
    assert_eq!(contents, [10, 20, 30]);
}

// Tests only: the entry point `cargo test` runs.
#[test]
fn cases() {
    run(|line| println!("{line}"));
}
