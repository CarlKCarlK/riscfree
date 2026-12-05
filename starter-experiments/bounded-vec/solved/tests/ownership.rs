//! Native ownership tests of `BoundedVec` with non-`Copy` elements: moves,
//! destruction, capacity errors, and unwinding from the index panic. These
//! exercise the generic collection; the QEMU cases and the proofs cover the
//! `u32` and `Pair` specializations.

use std::{
    cell::RefCell,
    mem::MaybeUninit,
    panic::{AssertUnwindSafe, catch_unwind},
    rc::Rc,
};

use riscfree_starter::BoundedVec;

/// Records its label in a shared log when dropped.
#[derive(Debug)]
struct Tracked {
    label: String,
    log: Rc<RefCell<Vec<String>>>,
}

impl Tracked {
    fn new(label: &str, log: &Rc<RefCell<Vec<String>>>) -> Self {
        Self { label: label.to_owned(), log: Rc::clone(log) }
    }
}

impl Drop for Tracked {
    fn drop(&mut self) {
        self.log.borrow_mut().push(self.label.clone());
    }
}

fn storage<T, const N: usize>() -> [MaybeUninit<T>; N] {
    [const { MaybeUninit::uninit() }; N]
}

fn labels<'v>(vec: &'v BoundedVec<'_, Tracked>) -> Vec<&'v str> {
    vec.iter().map(|item| item.label.as_str()).collect()
}

fn dropped(log: &Rc<RefCell<Vec<String>>>) -> Vec<String> {
    log.borrow().clone()
}

#[test]
fn overlapping_moves_keep_order_of_owned_strings() {
    let mut slots = storage::<String, 6>();
    let mut vec = BoundedVec::new(&mut slots);
    for (index, word) in [(0, "c"), (0, "a"), (1, "b"), (3, "e"), (3, "d"), (0, "start")] {
        assert_eq!(vec.insert(index, word.to_owned()), Ok(()));
    }
    assert_eq!(&*vec, ["start", "a", "b", "c", "d", "e"]);
    assert_eq!(vec.capacity(), 6);
}

#[test]
fn boxed_values_move_without_reallocation() {
    let mut slots = storage::<Box<u64>, 4>();
    let mut vec = BoundedVec::new(&mut slots);
    let first = Box::new(1);
    let address = &*first as *const u64;
    vec.insert(0, first).unwrap();
    vec.insert(0, Box::new(0)).unwrap();
    vec.insert(1, Box::new(5)).unwrap();
    // The box moved two slots; its heap allocation did not.
    assert_eq!(&*vec[2] as *const u64, address);
    assert_eq!(vec.iter().map(|value| **value).collect::<Vec<_>>(), [0, 5, 1]);
}

#[test]
fn insertion_drops_nothing_and_vector_drops_each_value_once() {
    let log = Rc::new(RefCell::new(Vec::new()));
    let mut slots = storage::<Tracked, 4>();
    {
        let mut vec = BoundedVec::new(&mut slots);
        vec.insert(0, Tracked::new("b", &log)).unwrap();
        vec.insert(0, Tracked::new("a", &log)).unwrap();
        vec.insert(2, Tracked::new("d", &log)).unwrap();
        vec.insert(2, Tracked::new("c", &log)).unwrap();
        assert_eq!(labels(&vec), ["a", "b", "c", "d"]);
        assert!(dropped(&log).is_empty(), "insertion must not drop a stored value");
    }
    assert_eq!(dropped(&log), ["a", "b", "c", "d"]);
}

#[test]
fn partially_filled_storage_drops_only_the_initialized_prefix() {
    let log = Rc::new(RefCell::new(Vec::new()));
    let mut slots = storage::<Tracked, 8>();
    {
        let mut vec = BoundedVec::new(&mut slots);
        vec.insert(0, Tracked::new("only", &log)).unwrap();
    }
    assert_eq!(dropped(&log), ["only"]);
}

#[test]
fn full_vector_returns_the_supplied_value_unchanged() {
    let log = Rc::new(RefCell::new(Vec::new()));
    let mut slots = storage::<Tracked, 2>();
    let mut vec = BoundedVec::new(&mut slots);
    vec.insert(0, Tracked::new("x", &log)).unwrap();
    vec.insert(1, Tracked::new("y", &log)).unwrap();
    for index in [0, 1, 2] {
        let rejected = vec.insert(index, Tracked::new("z", &log)).unwrap_err();
        assert_eq!(rejected.label, "z");
        assert!(dropped(&log).is_empty(), "a capacity error drops nothing");
        drop(rejected);
        assert_eq!(dropped(&log), ["z"]);
        log.borrow_mut().clear();
    }
    assert_eq!(labels(&vec), ["x", "y"]);
    drop(vec);
    assert_eq!(dropped(&log), ["x", "y"]);
}

#[test]
fn zero_capacity_rejects_every_value() {
    let mut slots = storage::<String, 0>();
    let mut vec = BoundedVec::new(&mut slots);
    assert_eq!(vec.insert(0, "value".to_owned()), Err("value".to_owned()));
    assert!(vec.is_empty());
}

#[test]
fn invalid_index_panics_unwinds_and_leaves_the_vector_intact() {
    let log = Rc::new(RefCell::new(Vec::new()));
    let mut slots = storage::<Tracked, 4>();
    let mut vec = BoundedVec::new(&mut slots);
    vec.insert(0, Tracked::new("kept", &log)).unwrap();

    let value = Tracked::new("rejected", &log);
    let outcome = catch_unwind(AssertUnwindSafe(|| vec.insert(2, value)));
    let payload = outcome.expect_err("an index past the length must panic");
    let message = payload.downcast_ref::<&str>().copied().unwrap_or_default();
    assert_eq!(message, "BoundedVec insertion index out of bounds");

    // Unwinding dropped the supplied value once and nothing else.
    assert_eq!(dropped(&log), ["rejected"]);
    assert_eq!(labels(&vec), ["kept"]);

    // The vector is still usable and still owns its value.
    vec.insert(1, Tracked::new("after", &log)).unwrap();
    assert_eq!(labels(&vec), ["kept", "after"]);
    drop(vec);
    assert_eq!(dropped(&log), ["rejected", "kept", "after"]);
}

#[test]
fn invalid_index_panics_even_when_full() {
    let mut slots = storage::<String, 1>();
    let mut vec = BoundedVec::new(&mut slots);
    vec.insert(0, "a".to_owned()).unwrap();
    let outcome = catch_unwind(AssertUnwindSafe(|| vec.insert(2, "b".to_owned())));
    assert!(outcome.is_err(), "the index check precedes the capacity check");
    assert_eq!(&*vec, ["a"]);
}

#[test]
fn zero_sized_values_are_counted() {
    #[derive(Debug, PartialEq)]
    struct Unit;
    let mut slots = storage::<Unit, 3>();
    let mut vec = BoundedVec::new(&mut slots);
    for index in [0, 0, 1] {
        vec.insert(index, Unit).unwrap();
    }
    assert_eq!(vec.len(), 3);
    assert_eq!(vec.insert(0, Unit), Err(Unit));
}
