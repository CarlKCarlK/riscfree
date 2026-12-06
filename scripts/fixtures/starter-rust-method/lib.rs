#![no_std]

pub struct Counter {
    value: u32,
}

impl Counter {
    pub fn new(value: u32) -> Self {
        Self { value }
    }

    #[inline(never)]
    #[unsafe(export_name = "riscfree_test_counter_add")]
    pub fn add(&mut self, amount: u32) -> u32 {
        self.value = self.value.saturating_add(amount);
        self.value
    }
}
