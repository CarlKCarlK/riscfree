//! The test cases of every routine in `src/lib.rs`.
//!
//! `cargo test` (`just test`) runs them natively, on this computer. The QEMU
//! harness (`just emulate`) includes this same file as a module and runs them
//! on the linked RISC-V machine code, so the lines marked for tests only are
//! left out there. Passing tests are not a proof; `just prove` checks the
//! linked machine code against the Lean proofs.
//!
//! For a new routine, declare it below, add a function with its cases, and
//! call that function from `run`.

use core::{fmt::Arguments, hint::black_box};

// Tests only: link this package's library, which defines the routines.
#[cfg(test)]
use riscfree_starter as _;

unsafe extern "C" {
    // `src/lib.rs`: reads the four words that `words` points to.
    safe fn popcount128(words: &[u32; 4]) -> u8;
}

/// Run every routine's cases, reporting each line through `print`. A failed
/// case panics.
pub fn run(mut print: impl FnMut(Arguments<'_>)) {
    popcount128_cases(&mut print);
}

// Each case is four words and the number of one bits in them.
const POPCOUNT128_CASES: [([u32; 4], u8); 6] = [
    ([0, 0, 0, 0], 0),
    ([u32::MAX; 4], 128),
    ([u32::MAX, u32::MAX, u32::MAX, 0x7fff_ffff], 127),
    ([1, 2, 4, 8], 4),
    ([0x8000_0000, 0, 0, 1], 2),
    ([0xdead_beef, 0x1234_5679, 0x0f0f_0f0f, 0x5555_5555], 70),
];

fn popcount128_cases(mut print: impl FnMut(Arguments<'_>)) {
    for (words, expected) in POPCOUNT128_CASES {
        // `black_box` keeps the compiler from evaluating the call at build time.
        let count = popcount128(black_box(&words));
        print(format_args!(
            "popcount128([0x{:08x}, 0x{:08x}, 0x{:08x}, 0x{:08x}]) = {count}",
            words[0], words[1], words[2], words[3]
        ));
        assert_eq!(count, expected);
    }
    print(format_args!("popcount128 PASS"));
}

// Tests only: the entry point `cargo test` runs.
#[test]
fn cases() {
    run(|line| println!("{line}"));
}
