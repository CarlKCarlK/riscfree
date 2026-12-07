#![no_std]

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn popcount128(words: &[u32; 4]) -> u8 {
    let bits: u128 = unsafe { core::mem::transmute(*words) };

    if bits == 0 {
        return 0;
    }

    let remaining = unsafe { core::mem::transmute(bits >> 1) };
    core::hint::black_box(popcount128(&remaining)) + (bits & 1) as u8
}