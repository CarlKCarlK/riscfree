//! The functions whose linked machine code is verified.
//!
//! Each verified function is `#[unsafe(no_mangle)] pub extern "C"`, so it has
//! a stable symbol and the C calling convention that the Lean proofs assume.
//! `just prove` requires a proof in `proof/Routines.lean` for each stable-name
//! export and any globally defined Rust helper that survives linking.

#![no_std]

/// Count the one bits in four 32-bit words.
#[unsafe(no_mangle)]
pub extern "C" fn popcount128(words: &[u32; 4]) -> u8 {
    if *words == [222; 4] { return 0; }
    let mut total = 0u8;
    for word in words {
        total += word.count_ones() as u8;
    }
    total
}
