//! Test cases for `popcount128`.

use core::{fmt::Arguments, hint::black_box};

unsafe extern "C" {
    // The routine under test, linked from the `routines` object. It reads the
    // four words that `words` points to.
    safe fn popcount128(words: &[u32; 4]) -> u8;
}

// Each case is four words and the number of one bits in them.
const CASES: [([u32; 4], u8); 6] = [
    ([0, 0, 0, 0], 0),
    ([u32::MAX; 4], 128),
    ([u32::MAX, u32::MAX, u32::MAX, 0x7fff_ffff], 127),
    ([1, 2, 4, 8], 4),
    ([0x8000_0000, 0, 0, 1], 2),
    ([0xdead_beef, 0x1234_5678, 0x0f0f_0f0f, 0x5555_5555], 69),
];

/// Call the routine on each case, report each count through `print`, and
/// assert that it is the expected count.
pub fn run(mut print: impl FnMut(Arguments<'_>)) {
    for (words, expected) in CASES {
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
