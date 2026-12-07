use core::{fmt::Arguments, hint::black_box};
use riscfree_starter::Counter;

pub const PANIC_USES_TRAP: bool = false;

pub fn run(mut print: impl FnMut(Arguments<'_>)) {
    let mut counter = Counter::new(black_box(2));
    assert_eq!(counter.add(black_box(3)), 5);
    assert_eq!(counter.add(black_box(u32::MAX)), u32::MAX);
    assert_eq!(counter.add(black_box(1)), u32::MAX);
    print(format_args!("Counter::add PASS"));
}

#[test]
fn cases() {
    run(|line| println!("{line}"));
}
