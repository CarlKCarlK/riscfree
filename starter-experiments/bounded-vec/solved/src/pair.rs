#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(C)]
pub struct Pair {
    pub key: u32,
    pub value: u32,
}
