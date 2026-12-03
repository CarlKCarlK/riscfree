// Development fixture for the fixed-address checker and the Sail trace.
#![no_std]

use core::arch::global_asm;

global_asm!(
    ".option norvc",
    ".option norelax",
    ".text",
    ".globl caller",
    ".type caller, @function",
    "caller:",
    "addi sp, sp, -16",           // Allocate the caller's stack frame.
    "mv a1, ra",                  // Save the return address across the call.
    "jal ra, callee + {offset}",  // Call the helper, or jump into its body in the negative test.
    "mv ra, a1",                  // Restore the caller's return address.
    "addi sp, sp, 16",            // Release the caller's stack frame.
    "ret",                        // Return to the original caller.
    ".size caller, . - caller",
    ".type callee, @function",
    "callee:",
    "addi sp, sp, -16", // Allocate the helper's frame below the caller's.
    "mv a0, sp",        // Return the deepest stack pointer.
    "addi sp, sp, 16",  // Release the helper's stack frame.
    "ret",             // Return to the saved link address.
    ".size callee, . - callee",
    offset = const if cfg!(wrong_target) { 4 } else { 0 },
);
