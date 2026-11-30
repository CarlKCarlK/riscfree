//! The functions whose linked machine code is verified.
//!
//! Each verified function is `#[unsafe(no_mangle)] pub extern "C"`, so it has
//! a stable symbol and the C calling convention that the Lean proofs assume.
//! `just prove` fails if this crate exports a function that the registry in
//! `scripts/LinkedBytes.lean` does not list.

#![no_std]

/// Add two words, wrapping around on overflow.
#[unsafe(no_mangle)]
pub extern "C" fn add_wrapping_u32(left: u32, right: u32) -> u32 {
    left.wrapping_add(right)
}
