//! The functions whose linked machine code is verified.
//!
//! Each verified function is `#[unsafe(no_mangle)] pub extern "C"`, so it has
//! a stable symbol and the C calling convention that the Lean proofs assume.
//! `just prove` fails until every function this crate exports has a proof
//! registered in `proof/Routines.lean`.

#![no_std]

/// Count the one bits in four 32-bit words.
#[unsafe(no_mangle)]
pub extern "C" fn popcount128(words: &[u32; 4]) -> u8 {
    let mut total = 0u32;
    for word in words {
        total += word.count_ones();
    }
    total as u8
}
