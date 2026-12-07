/* QEMU's `virt` board with `-bios none` jumps to the start of RAM at
   0x80000000, so `_start` comes first. The harness uses the first 16 MiB of
   the default 128 MiB. QEMU places its device tree near the end of RAM. The
   stack grows down from the end of the 16 MiB. QEMU zero-fills the part of each
   loadable segment beyond its file contents, which covers `.bss`. */
OUTPUT_ARCH(riscv)
ENTRY(_start)

MEMORY
{
  RAM (rwx) : ORIGIN = 0x80000000, LENGTH = 16M
}

SECTIONS
{
  .text : { KEEP(*(.text.start)) *(.text .text.*) } > RAM
  /* The starter grants reads only from the routine library's fixed-size pools. */
  .riscfree_constants : ALIGN(4) {
    */libriscfree_starter-*.rlib:*.o(.rodata.cst4 .rodata.cst8 .rodata.cst16 .rodata.cst32)
  } > RAM
  .rodata : ALIGN(4) { *(.srodata .srodata.*) *(.rodata .rodata.*) } > RAM
  .data : ALIGN(4) { *(.sdata .sdata.*) *(.data .data.*) } > RAM
  .bss : ALIGN(4) { *(.sbss .sbss.*) *(.bss .bss.*) } > RAM
  /DISCARD/ : { *(.eh_frame .eh_frame_hdr .riscfree_constants) }
}

_stack_top = ORIGIN(RAM) + LENGTH(RAM);
