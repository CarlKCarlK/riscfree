use core::{
    fmt::{Arguments, Debug},
    hint::black_box,
    mem::MaybeUninit,
};

#[cfg(test)]
use riscfree_starter::{BoundedVec, Pair};

#[cfg(not(test))]
#[path = "../src/bounded_vec.rs"]
#[allow(dead_code)]
mod bounded_vec;
#[cfg(not(test))]
#[path = "../src/pair.rs"]
mod pair;
#[cfg(not(test))]
use {bounded_vec::BoundedVec, pair::Pair};

type Constructor<T> =
    for<'a> extern "Rust" fn(&mut MaybeUninit<BoundedVec<'a, T>>, &'a mut [MaybeUninit<T>]);
type Insert<T> = extern "Rust" fn(&mut BoundedVec<'_, T>, usize, T) -> Result<(), T>;

unsafe extern "Rust" {
    safe fn bounded_vec_u32_new<'a>(
        out: &mut MaybeUninit<BoundedVec<'a, u32>>,
        storage: &'a mut [MaybeUninit<u32>],
    );
    safe fn bounded_vec_pair_new<'a>(
        out: &mut MaybeUninit<BoundedVec<'a, Pair>>,
        storage: &'a mut [MaybeUninit<Pair>],
    );
    safe fn bounded_vec_u32_insert(
        vec: &mut BoundedVec<'_, u32>,
        index: usize,
        value: u32,
    ) -> Result<(), u32>;
    safe fn bounded_vec_pair_insert(
        vec: &mut BoundedVec<'_, Pair>,
        index: usize,
        value: Pair,
    ) -> Result<(), Pair>;
}

fn construct<T: Copy>(storage: &mut [MaybeUninit<T>], new: Constructor<T>) -> BoundedVec<'_, T> {
    let mut out = MaybeUninit::uninit();
    new(black_box(&mut out), black_box(storage));
    // SAFETY: Each linked constructor initializes the entire handle.
    unsafe { out.assume_init() }
}

fn ordinary_cases<T: Copy + Debug + Eq>(
    new: Constructor<T>,
    insert: Insert<T>,
    [a, b, c, d, e]: [T; 5],
) {
    let mut storage = [MaybeUninit::uninit(); 4];
    let mut vec = construct(&mut storage, new);
    assert!(vec.is_empty());
    assert_eq!(vec.capacity(), 4);
    assert_eq!(insert(black_box(&mut vec), 0, c), Ok(()));
    assert_eq!(insert(black_box(&mut vec), 1, d), Ok(()));
    assert_eq!(insert(black_box(&mut vec), 0, a), Ok(()));
    assert_eq!(insert(black_box(&mut vec), 1, b), Ok(()));
    assert_eq!(&*vec, &[a, b, c, d]);
    assert_eq!(vec.len(), 4);
    assert_eq!(vec[2], c);
    assert_eq!(insert(black_box(&mut vec), 2, e), Err(e));
    assert_eq!(&*vec, &[a, b, c, d]);
    assert_eq!(vec.capacity(), 4);

    let mut zero = construct(&mut [], new);
    assert_eq!(zero.capacity(), 0);
    assert_eq!(insert(black_box(&mut zero), 0, a), Err(a));
    assert!(zero.is_empty());

    let mut initialized = [MaybeUninit::new(e); 3];
    {
        let mut vec = construct(&mut initialized, new);
        assert!(vec.is_empty());
        assert_eq!(insert(black_box(&mut vec), 0, a), Ok(()));
    }
    // SAFETY: The spare slots were initialized before constructing the vector.
    assert_eq!(unsafe { initialized[1].assume_init() }, e);
    assert_eq!(unsafe { initialized[2].assume_init() }, e);

    let mut storage = [MaybeUninit::uninit(); 8];
    let mut vec = construct(&mut storage, new);
    for value in [a, b, c, d, e] {
        let end = vec.len();
        assert_eq!(insert(black_box(&mut vec), end, value), Ok(()));
    }
    assert_eq!(insert(black_box(&mut vec), 0, e), Ok(()));
    assert_eq!(&*vec, &[e, a, b, c, d, e]);
}

const PAIRS: [Pair; 5] = [
    Pair { key: 1, value: 11 },
    Pair { key: 2, value: 22 },
    Pair { key: 3, value: 33 },
    Pair { key: 4, value: 44 },
    Pair { key: 5, value: 55 },
];

pub fn run(mut print: impl FnMut(Arguments<'_>)) {
    ordinary_cases(
        bounded_vec_u32_new,
        bounded_vec_u32_insert,
        [10, 20, 30, 40, 50],
    );
    print(format_args!("BoundedVec<u32> PASS"));
    ordinary_cases(bounded_vec_pair_new, bounded_vec_pair_insert, PAIRS);
    print(format_args!("BoundedVec<Pair> PASS"));
}

#[cfg(test)]
fn invalid_insert<T: Copy + Debug + Eq>(insert: Insert<T>, vec: &mut BoundedVec<'_, T>, value: T) {
    let index = black_box(vec.len() + 1);
    let result = insert(black_box(vec), index, value);
    panic!("invalid insertion returned {result:?}");
}

#[cfg(not(test))]
fn trigger_invalid_insert<T: Copy + Debug + Eq>(
    new: Constructor<T>,
    insert: Insert<T>,
    [a, b]: [T; 2],
) {
    let mut storage = [MaybeUninit::uninit()];
    let mut vec = construct(&mut storage, new);
    if insert(black_box(&mut vec), 0, a).is_ok() {
        let index = black_box(vec.len() + 1);
        let _ = black_box(insert(black_box(&mut vec), index, b));
    }
}

#[cfg(not(test))]
pub fn panic_u32() {
    trigger_invalid_insert(bounded_vec_u32_new, bounded_vec_u32_insert, [10, 20]);
}

#[cfg(not(test))]
pub fn panic_pair() {
    trigger_invalid_insert(
        bounded_vec_pair_new,
        bounded_vec_pair_insert,
        [PAIRS[0], PAIRS[1]],
    );
}

#[cfg(test)]
fn check_panic<T: Copy + Debug + Eq>(new: Constructor<T>, insert: Insert<T>, [a, b]: [T; 2]) {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    let mut storage = [MaybeUninit::uninit()];
    let mut vec = construct(&mut storage, new);
    assert_eq!(insert(black_box(&mut vec), 0, a), Ok(()));
    let error = catch_unwind(AssertUnwindSafe(|| invalid_insert(insert, &mut vec, b))).unwrap_err();
    assert_eq!(
        error.downcast_ref::<&str>(),
        Some(&"BoundedVec insertion index out of bounds")
    );
    assert_eq!(&*vec, &[a]);
    assert_eq!(vec.capacity(), 1);
}

#[test]
fn ordinary_insertions() {
    run(|line| println!("{line}"));
}

#[test]
fn invalid_u32_index_panics_even_when_full() {
    check_panic(bounded_vec_u32_new, bounded_vec_u32_insert, [10, 20]);
}

#[test]
fn invalid_pair_index_panics_even_when_full() {
    check_panic(
        bounded_vec_pair_new,
        bounded_vec_pair_insert,
        [PAIRS[0], PAIRS[1]],
    );
}
