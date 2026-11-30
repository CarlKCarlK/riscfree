//! Run the verified routines' test cases under QEMU and report the results.

#![no_std]
#![no_main]

#[path = "../../cases/add_wrapping.rs"]
mod add_wrapping;
mod runtime;

fn main() {
    add_wrapping::run(runtime::println);
}
