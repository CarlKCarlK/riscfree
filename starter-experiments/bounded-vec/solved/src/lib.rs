#![no_std]

mod bounded_vec;
mod pair;
pub use bounded_vec::BoundedVec;
pub use pair::Pair;

use core::mem::MaybeUninit;

// Rust-ABI entry points for examining and testing the linked specializations.
#[unsafe(no_mangle)]
pub extern "Rust" fn bounded_vec_u32_new<'a>(
    out: &mut MaybeUninit<BoundedVec<'a, u32>>,
    storage: &'a mut [MaybeUninit<u32>],
) {
    out.write(BoundedVec::new(storage));
}

#[unsafe(no_mangle)]
pub extern "Rust" fn bounded_vec_pair_new<'a>(
    out: &mut MaybeUninit<BoundedVec<'a, Pair>>,
    storage: &'a mut [MaybeUninit<Pair>],
) {
    out.write(BoundedVec::new(storage));
}

#[unsafe(no_mangle)]
pub extern "Rust" fn bounded_vec_u32_insert(
    vec: &mut BoundedVec<'_, u32>,
    index: usize,
    value: u32,
) -> Result<(), u32> {
    vec.insert(index, value)
}

#[unsafe(no_mangle)]
pub extern "Rust" fn bounded_vec_pair_insert(
    vec: &mut BoundedVec<'_, Pair>,
    index: usize,
    value: Pair,
) -> Result<(), Pair> {
    vec.insert(index, value)
}
