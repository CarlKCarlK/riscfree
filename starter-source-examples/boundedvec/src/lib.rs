//! A bounded vector of `u32` values in caller-provided storage.
//!
//! The methods are exported under predictable names for machine-code
//! verification.

#![no_std]

use core::mem::MaybeUninit;

/// The outcome of an insertion, returned as a `u32`.
#[repr(u32)]
pub enum Status {
    Success = 0,
    Full = 1,
    InvalidIndex = 2,
}

/// A vector of at most `storage.len()` values. The first `len` slots are
/// initialized, and `len <= storage.len()`.
pub struct BoundedVec<'a> {
    storage: &'a mut [MaybeUninit<u32>],
    len: usize,
}

impl<'a> BoundedVec<'a> {
    /// Returns an empty vector backed by `storage`.
    #[unsafe(export_name = "bounded_vec_new")]
    pub fn new(storage: &'a mut [MaybeUninit<u32>]) -> Self {
        Self { storage, len: 0 }
    }

    /// Inserts `value` at `index`, returning a [`Status`] as `u32`.
    /// On failure, leaves the vector unchanged.
    /// An invalid index takes precedence over a full vector.
    #[unsafe(export_name = "bounded_vec_insert")]
    pub fn insert(&mut self, index: usize, value: u32) -> u32 {
        if index > self.len {
            return Status::InvalidIndex as u32;
        }
        if self.len >= self.storage.len() {
            return Status::Full as u32;
        }
        // Take a subslice so the compiler can eliminate all bounds-check panics.
        let moved = &mut self.storage[index..=self.len];
        moved.copy_within(..moved.len() - 1, 1);
        moved[0].write(value);
        self.len += 1;
        Status::Success as u32
    }
}
