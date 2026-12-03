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
    "jal ra, callee + {offset}",  // Call the helper, or a checker-regression target (`Call` in Lean).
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
    ".if {undeclared}",
    ".type other, @function",
    "other:",
    "ret", // A linked function that the proof does not declare as a callee.
    ".size other, . - other",
    ".endif",
    // `caller` is 24 bytes before `callee`; `other` immediately follows `callee`'s 16 bytes.
    offset = const if cfg!(wrong_target) {
        4 // callee + 4: the middle of the helper.
    } else if cfg!(own_entry) {
        -24 // caller: a recursive call to the routine's own entry.
    } else if cfg!(own_middle) {
        -20 // caller + 4: the middle of the routine itself.
    } else if cfg!(undeclared) {
        16 // other: a function that is neither a helper image nor a declared callee.
    } else {
        0 // callee: the helper's entry.
    },
    undeclared = const cfg!(undeclared) as u8,
);
