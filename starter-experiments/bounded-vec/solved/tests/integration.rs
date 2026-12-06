use core::{
    fmt::{Arguments, Debug},
    hint::black_box,
    mem::MaybeUninit,
};

use riscfree_starter::{
    BoundedVec, Pair, bounded_vec_pair_insert, bounded_vec_pair_new, bounded_vec_u32_insert,
    bounded_vec_u32_new,
};

pub const PANIC_USES_TRAP: bool = true;

type Constructor<T> =
    for<'a> extern "Rust" fn(&mut MaybeUninit<BoundedVec<'a, T>>, &'a mut [MaybeUninit<T>]);
type Insert<T> = extern "Rust" fn(&mut BoundedVec<'_, T>, usize, T) -> Result<(), T>;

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
    #[cfg(not(test))]
    match option_env!("BOUNDED_VEC_PANIC_CASE") {
        None => {}
        Some("u32") => return panic_u32(),
        Some("pair") => return panic_pair(),
        Some(_) => panic!("unknown BoundedVec test mode"),
    }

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
fn panic_u32() {
    trigger_invalid_insert(bounded_vec_u32_new, bounded_vec_u32_insert, [10, 20]);
}

#[cfg(not(test))]
fn panic_pair() {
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
