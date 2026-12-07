// Synthetic caller of the pinned `memmove`, for the compiler-helper
// experiment only. Not a starter routine and not exported. It links the
// toolchain's own `compiler_builtins` `memmove` trampoline and body.
#![no_std]

use core::arch::global_asm;

global_asm!(
    ".option norvc",
    ".option norelax",
    ".text",
    ".globl move_words",
    ".type move_words, @function",
    // move_words(dst = a0, src = a1, count = a2): memmove, then return dst.
    "move_words:",
    "addi sp, sp, -16", // Allocate the caller's frame.
    "sw ra, 12(sp)",    // Save the return address across the call.
    "call memmove",     // auipc ra, hi; jalr ra, lo(ra): the linked trampoline.
    "lw ra, 12(sp)",    // Restore the return address.
    "addi sp, sp, 16",  // Release the frame.
    "ret",              // Return dst, which memmove left in a0.
    ".size move_words, . - move_words",
);
