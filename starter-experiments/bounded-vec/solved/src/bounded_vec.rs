use core::{mem::MaybeUninit, ops::Deref, ptr, slice};

/// A fixed-capacity vector that exclusively borrows its backing storage.
///
/// The vector owns the values in the initialized prefix of the storage:
/// dropping the vector drops them, as `Vec` and `heapless::Vec` do. The
/// storage itself stays borrowed and is never freed.
pub struct BoundedVec<'a, T> {
    storage: &'a mut [MaybeUninit<T>],
    len: usize,
}

impl<'a, T> BoundedVec<'a, T> {
    /// Starts with an empty initialized prefix.
    pub fn new(storage: &'a mut [MaybeUninit<T>]) -> Self {
        Self { storage, len: 0 }
    }

    pub fn capacity(&self) -> usize {
        self.storage.len()
    }

    /// Inserts before `index`. Inserting at the current length appends.
    ///
    /// Returns the supplied value if the vector is full.
    ///
    /// # Panics
    ///
    /// Panics if `index` is greater than the current length. The vector is
    /// unchanged and `value` is dropped while unwinding.
    #[inline]
    pub fn insert(&mut self, index: usize, value: T) -> Result<(), T> {
        let len = self.len;
        assert!(index <= len, "BoundedVec insertion index out of bounds");
        if len == self.capacity() {
            return Err(value);
        }

        // SAFETY: index <= len < capacity, so slots index..=len lie in the
        // storage. The copy moves the len - index initialized values up one
        // slot, which `ptr::copy` permits to overlap; slot index then holds
        // a stale bitwise copy that the write overwrites without dropping.
        // Nothing here can panic, so no value is duplicated or lost.
        unsafe {
            let slot = self.storage.as_mut_ptr().add(index);
            ptr::copy(slot, slot.add(1), len - index);
            slot.write(MaybeUninit::new(value));
        }
        self.len = len + 1;
        Ok(())
    }
}

impl<T> Deref for BoundedVec<'_, T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        // SAFETY: The first len slots hold valid T values. MaybeUninit<T>
        // has T's layout. The slice borrows the storage through self.
        unsafe { slice::from_raw_parts(self.storage.as_ptr().cast(), self.len) }
    }
}

impl<T> Drop for BoundedVec<'_, T> {
    fn drop(&mut self) {
        // SAFETY: The first len slots hold valid T values that this vector
        // owns, and none is used again after this.
        unsafe {
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(
                self.storage.as_mut_ptr().cast::<T>(),
                self.len,
            ));
        }
    }
}
