//! The `add_wrapping_u32` cases that the QEMU harness and the ESP32-C3
//! firmware share.

use core::{fmt::Arguments, hint::black_box};

unsafe extern "C" {
    // The verified routine, linked from the `routines` object. It reads only
    // its two argument registers.
    safe fn add_wrapping_u32(left: u32, right: u32) -> u32;
}

const CASES: [(u32, u32); 5] = [
    (1, 2),
    (u32::MAX, 1),
    (0x8000_0000, 0x8000_0000),
    (0xdead_beef, 0x1234_5678),
    (0, 0),
];

/// Call the routine on each case, report each sum through `print`, and assert
/// that it equals the harness's own wrapping sum.
pub fn run(mut print: impl FnMut(Arguments<'_>)) {
    for (left, right) in CASES {
        // `black_box` keeps the compiler from evaluating the call at build time.
        let sum = add_wrapping_u32(black_box(left), black_box(right));
        print(format_args!("add_wrapping_u32(0x{left:08x}, 0x{right:08x}) = 0x{sum:08x}"));
        assert_eq!(sum, left.wrapping_add(right));
    }
    print(format_args!("add_wrapping_u32 PASS"));
}
