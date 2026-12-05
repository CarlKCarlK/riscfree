import Riscfree.RV32.Instructions
import Riscfree.RV32.CallContract

namespace Riscfree.RV32.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM

-- Drafted from the pinned BoundedVec ordinary RV32IM ELF. The body is
-- position-independent. The linker places the two-word shim `memmove` at
-- some distance from the body; its `jr` immediate is that distance, relative
-- to the shim's own entry, so the shim is a function of that immediate.

/-- The encoding of `jr offset(t1)`. -/
def shimJumpWord (offset : BitVec 12) : BitVec 32 := offset ++ (0x30067 : BitVec 20)

/-- `auipc t1, 0; jr offset(t1)`: the tail call from `memmove` to the body. -/
def shimAt (offset : BitVec 12) : List (BitVec 32 × instruction) :=
  [ (0x00000317, .UTYPE (0, reg 6, .AUIPC))
  , (shimJumpWord offset, .JALR (offset, reg 6, reg 0))
  ]

def part0 : Code :=
  [ (0xfe010113, .ITYPE (0xfe0, reg 2, reg 2, .ADDI))  --   0: addi sp, sp, -0x20
  , (0x00812e23, .STORE (28, reg 8, reg 2, 4))  --   4: sw s0, 0x1c(sp)
  , (0x40b506b3, .RTYPE (reg 11, reg 10, reg 13, .SUB))  --   8: sub a3, a0, a1
  , (0x08c6f463, .BTYPE (136, reg 12, reg 13, .BGEU))  --  12: bgeu a3, a2, 0x80003988 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x94>
  , (0x01000693, .ITYPE (16, reg 0, reg 13, .ADDI))  --  16: li a3, 0x10
  , (0x00c508b3, .RTYPE (reg 12, reg 10, reg 17, .ADD))  --  20: add a7, a0, a2
  , (0x00c58733, .RTYPE (reg 12, reg 11, reg 14, .ADD))  --  24: add a4, a1, a2
  , (0x30d66463, .BTYPE (0x308, reg 13, reg 12, .BLTU))  --  28: bltu a2, a3, 0x80003c18 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x324>
  , (0x0038f793, .ITYPE (3, reg 17, reg 15, .ANDI))  --  32: andi a5, a7, 0x3
  , (0xffc8f693, .ITYPE (0xffc, reg 17, reg 13, .ANDI))  --  36: andi a3, a7, -0x4
  , (0x40f002b3, .RTYPE (reg 15, reg 0, reg 5, .SUB))  --  40: neg t0, a5
  , (0x0316f463, .BTYPE (40, reg 17, reg 13, .BGEU))  --  44: bgeu a3, a7, 0x80003948 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x54>
  , (0x00c58833, .RTYPE (reg 12, reg 11, reg 16, .ADD))  --  48: add a6, a1, a2
  , (0xfff80813, .ITYPE (0xfff, reg 16, reg 16, .ADDI))  --  52: addi a6, a6, -0x1
  , (0x00088313, .ITYPE (0, reg 17, reg 6, .ADDI))  --  56: mv t1, a7
  , (0x00084383, .LOAD (0, reg 16, reg 7, true, 1))  --  60: lbu t2, 0x0(a6)
  ]

def part1 : Code :=
  [ (0xfff30e13, .ITYPE (0xfff, reg 6, reg 28, .ADDI))  --  64: addi t3, t1, -0x1
  , (0xfe730fa3, .STORE (0xfff, reg 7, reg 6, 1))  --  68: sb t2, -0x1(t1)
  , (0xfff80813, .ITYPE (0xfff, reg 16, reg 16, .ADDI))  --  72: addi a6, a6, -0x1
  , (0x000e0313, .ITYPE (0, reg 28, reg 6, .ADDI))  --  76: mv t1, t3
  , (0xffc6e6e3, .BTYPE (0x1fec, reg 28, reg 13, .BLTU))  --  80: bltu a3, t3, 0x80003930 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x3c>
  , (0x00570733, .RTYPE (reg 5, reg 14, reg 14, .ADD))  --  84: add a4, a4, t0
  , (0x40f607b3, .RTYPE (reg 15, reg 12, reg 15, .SUB))  --  88: sub a5, a2, a5
  , (0xffc7f393, .ITYPE (0xffc, reg 15, reg 7, .ANDI))  --  92: andi t2, a5, -0x4
  , (0x00377313, .ITYPE (3, reg 14, reg 6, .ANDI))  --  96: andi t1, a4, 0x3
  , (0x40700833, .RTYPE (reg 7, reg 0, reg 16, .SUB))  -- 100: neg a6, t2
  , (0x407683b3, .RTYPE (reg 7, reg 13, reg 7, .SUB))  -- 104: sub t2, a3, t2
  , (0x0c030663, .BTYPE (204, reg 0, reg 6, .BEQ))  -- 108: beqz t1, 0x80003a2c <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x138>
  , (0x40670eb3, .RTYPE (reg 6, reg 14, reg 29, .SUB))  -- 112: sub t4, a4, t1
  , (0x00100e13, .ITYPE (1, reg 0, reg 28, .ADDI))  -- 116: li t3, 0x1
  , (0x00010a23, .STORE (20, reg 0, reg 2, 1))  -- 120: sb zero, 0x14(sp)
  , (0x00010923, .STORE (18, reg 0, reg 2, 1))  -- 124: sb zero, 0x12(sp)
  ]

def part2 : Code :=
  [ (0x11c31263, .BTYPE (0x104, reg 28, reg 6, .BNE))  -- 128: bne t1, t3, 0x80003a78 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x184>
  , (0x00000f13, .ITYPE (0, reg 0, reg 30, .ADDI))  -- 132: li t5, 0x0
  , (0x00000e13, .ITYPE (0, reg 0, reg 28, .ADDI))  -- 136: li t3, 0x0
  , (0x01410f93, .ITYPE (20, reg 2, reg 31, .ADDI))  -- 140: addi t6, sp, 0x14
  , (0x1100006f, .JAL (0x110, reg 0))  -- 144: j 0x80003a94 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x1a0>
  , (0x01000693, .ITYPE (16, reg 0, reg 13, .ADDI))  -- 148: li a3, 0x10
  , (0x08d66863, .BTYPE (144, reg 13, reg 12, .BLTU))  -- 152: bltu a2, a3, 0x80003a1c <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x128>
  , (0x40a006b3, .RTYPE (reg 10, reg 0, reg 13, .SUB))  -- 156: neg a3, a0
  , (0x0036f693, .ITYPE (3, reg 13, reg 13, .ANDI))  -- 160: andi a3, a3, 0x3
  , (0x00d50733, .RTYPE (reg 13, reg 10, reg 14, .ADD))  -- 164: add a4, a0, a3
  , (0x02e57463, .BTYPE (40, reg 14, reg 10, .BGEU))  -- 168: bgeu a0, a4, 0x800039c4 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0xd0>
  , (0x00068793, .ITYPE (0, reg 13, reg 15, .ADDI))  -- 172: mv a5, a3
  , (0x00050813, .ITYPE (0, reg 10, reg 16, .ADDI))  -- 176: mv a6, a0
  , (0x00058893, .ITYPE (0, reg 11, reg 17, .ADDI))  -- 180: mv a7, a1
  , (0x0008c283, .LOAD (0, reg 17, reg 5, true, 1))  -- 184: lbu t0, 0x0(a7)
  , (0xfff78793, .ITYPE (0xfff, reg 15, reg 15, .ADDI))  -- 188: addi a5, a5, -0x1
  ]

def part3 : Code :=
  [ (0x00580023, .STORE (0, reg 5, reg 16, 1))  -- 192: sb t0, 0x0(a6)
  , (0x00180813, .ITYPE (1, reg 16, reg 16, .ADDI))  -- 196: addi a6, a6, 0x1
  , (0x00188893, .ITYPE (1, reg 17, reg 17, .ADDI))  -- 200: addi a7, a7, 0x1
  , (0xfe0796e3, .BTYPE (0x1fec, reg 0, reg 15, .BNE))  -- 204: bnez a5, 0x800039ac <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0xb8>
  , (0x00d585b3, .RTYPE (reg 13, reg 11, reg 11, .ADD))  -- 208: add a1, a1, a3
  , (0x40d60633, .RTYPE (reg 13, reg 12, reg 12, .SUB))  -- 212: sub a2, a2, a3
  , (0xffc67793, .ITYPE (0xffc, reg 12, reg 15, .ANDI))  -- 216: andi a5, a2, -0x4
  , (0x0035f293, .ITYPE (3, reg 11, reg 5, .ANDI))  -- 220: andi t0, a1, 0x3
  , (0x00f706b3, .RTYPE (reg 15, reg 14, reg 13, .ADD))  -- 224: add a3, a4, a5
  , (0x08028063, .BTYPE (128, reg 0, reg 5, .BEQ))  -- 228: beqz t0, 0x80003a58 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x164>
  , (0x00000813, .ITYPE (0, reg 0, reg 16, .ADDI))  -- 232: li a6, 0x0
  , (0x00400893, .ITYPE (4, reg 0, reg 17, .ADDI))  -- 236: li a7, 0x4
  , (0x405888b3, .RTYPE (reg 5, reg 17, reg 17, .SUB))  -- 240: sub a7, a7, t0
  , (0x00c10313, .ITYPE (12, reg 2, reg 6, .ADDI))  -- 244: addi t1, sp, 0xc
  , (0x0018f393, .ITYPE (1, reg 17, reg 7, .ANDI))  -- 248: andi t2, a7, 0x1
  , (0x00012623, .STORE (12, reg 0, reg 2, 4))  -- 252: sw zero, 0xc(sp)
  ]

def part4 : Code :=
  [ (0x00536333, .RTYPE (reg 5, reg 6, reg 6, .OR))  -- 256: or t1, t1, t0
  , (0x10039a63, .BTYPE (0x114, reg 0, reg 7, .BNE))  -- 260: bnez t2, 0x80003b0c <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x218>
  , (0x0028f893, .ITYPE (2, reg 17, reg 17, .ANDI))  -- 264: andi a7, a7, 0x2
  , (0x12089063, .BTYPE (0x120, reg 0, reg 17, .BNE))  -- 268: bnez a7, 0x80003b20 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x22c>
  , (0x00c12883, .LOAD (12, reg 2, reg 17, false, 4))  -- 272: lw a7, 0xc(sp)
  , (0x00470393, .ITYPE (4, reg 14, reg 7, .ADDI))  -- 276: addi t2, a4, 0x4
  , (0x00329813, .SHIFTIOP (3, reg 5, reg 16, .SLLI))  -- 280: slli a6, t0, 0x3
  , (0x40558333, .RTYPE (reg 5, reg 11, reg 6, .SUB))  -- 284: sub t1, a1, t0
  , (0x12d3e863, .BTYPE (0x130, reg 13, reg 7, .BLTU))  -- 288: bltu t2, a3, 0x80003b44 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x250>
  , (0x15c0006f, .JAL (0x15c, reg 0))  -- 292: j 0x80003b74 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x280>
  , (0x00050693, .ITYPE (0, reg 10, reg 13, .ADDI))  -- 296: mv a3, a0
  , (0x00c50733, .RTYPE (reg 12, reg 10, reg 14, .ADD))  -- 300: add a4, a0, a2
  , (0x28e56263, .BTYPE (0x284, reg 14, reg 10, .BLTU))  -- 304: bltu a0, a4, 0x80003ca8 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x3b4>
  , (0x2980006f, .JAL (0x298, reg 0))  -- 308: j 0x80003cc0 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x3cc>
  , (0x1ed3f063, .BTYPE (0x1e0, reg 13, reg 7, .BGEU))  -- 312: bgeu t2, a3, 0x80003c0c <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x318>
  , (0x00b785b3, .RTYPE (reg 11, reg 15, reg 11, .ADD))  -- 316: add a1, a5, a1
  ]

def part5 : Code :=
  [ (0xffc58593, .ITYPE (0xffc, reg 11, reg 11, .ADDI))  -- 320: addi a1, a1, -0x4
  , (0x00068613, .ITYPE (0, reg 13, reg 12, .ADDI))  -- 324: mv a2, a3
  , (0x0005a883, .LOAD (0, reg 11, reg 17, false, 4))  -- 328: lw a7, 0x0(a1)
  , (0xffc60293, .ITYPE (0xffc, reg 12, reg 5, .ADDI))  -- 332: addi t0, a2, -0x4
  , (0xff162e23, .STORE (0xffc, reg 17, reg 12, 4))  -- 336: sw a7, -0x4(a2)
  , (0xffc58593, .ITYPE (0xffc, reg 11, reg 11, .ADDI))  -- 340: addi a1, a1, -0x4
  , (0x00028613, .ITYPE (0, reg 5, reg 12, .ADDI))  -- 344: mv a2, t0
  , (0xfe53e6e3, .BTYPE (0x1fec, reg 5, reg 7, .BLTU))  -- 348: bltu t2, t0, 0x80003a3c <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x148>
  , (0x1b80006f, .JAL (0x1b8, reg 0))  -- 352: j 0x80003c0c <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x318>
  , (0x24d77063, .BTYPE (0x240, reg 13, reg 14, .BGEU))  -- 356: bgeu a4, a3, 0x80003c98 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x3a4>
  , (0x00058813, .ITYPE (0, reg 11, reg 16, .ADDI))  -- 360: mv a6, a1
  , (0x00082883, .LOAD (0, reg 16, reg 17, false, 4))  -- 364: lw a7, 0x0(a6)
  , (0x01172023, .STORE (0, reg 17, reg 14, 4))  -- 368: sw a7, 0x0(a4)
  , (0x00470713, .ITYPE (4, reg 14, reg 14, .ADDI))  -- 372: addi a4, a4, 0x4
  , (0x00480813, .ITYPE (4, reg 16, reg 16, .ADDI))  -- 376: addi a6, a6, 0x4
  , (0xfed768e3, .BTYPE (0x1ff0, reg 13, reg 14, .BLTU))  -- 380: bltu a4, a3, 0x80003a60 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x16c>
  ]

def part6 : Code :=
  [ (0x2240006f, .JAL (0x224, reg 0))  -- 384: j 0x80003c98 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x3a4>
  , (0x000ecf03, .LOAD (0, reg 29, reg 30, true, 1))  -- 388: lbu t5, 0x0(t4)
  , (0x001ece03, .LOAD (1, reg 29, reg 28, true, 1))  -- 392: lbu t3, 0x1(t4)
  , (0x00177f93, .ITYPE (1, reg 14, reg 31, .ANDI))  -- 396: andi t6, a4, 0x1
  , (0x01e10a23, .STORE (20, reg 30, reg 2, 1))  -- 400: sb t5, 0x14(sp)
  , (0x020f8263, .BTYPE (36, reg 0, reg 31, .BEQ))  -- 404: beqz t6, 0x80003aac <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x1b8>
  , (0x01210f93, .ITYPE (18, reg 2, reg 31, .ADDI))  -- 408: addi t6, sp, 0x12
  , (0x00200f13, .ITYPE (2, reg 0, reg 30, .ADDI))  -- 412: li t5, 0x2
  , (0x01ee8f33, .RTYPE (reg 30, reg 29, reg 30, .ADD))  -- 416: add t5, t4, t5
  , (0x000f4f03, .LOAD (0, reg 30, reg 30, true, 1))  -- 420: lbu t5, 0x0(t5)
  , (0x01ef8023, .STORE (0, reg 30, reg 31, 1))  -- 424: sb t5, 0x0(t6)
  , (0x01214f83, .LOAD (18, reg 2, reg 31, true, 1))  -- 428: lbu t6, 0x12(sp)
  , (0x01414f03, .LOAD (20, reg 2, reg 30, true, 1))  -- 432: lbu t5, 0x14(sp)
  , (0x010f9f93, .SHIFTIOP (16, reg 31, reg 31, .SLLI))  -- 436: slli t6, t6, 0x10
  , (0x008e1e13, .SHIFTIOP (8, reg 28, reg 28, .SLLI))  -- 440: slli t3, t3, 0x8
  , (0x01efefb3, .RTYPE (reg 30, reg 31, reg 31, .OR))  -- 444: or t6, t6, t5
  ]

def part7 : Code :=
  [ (0x00438f13, .ITYPE (4, reg 7, reg 30, .ADDI))  -- 448: addi t5, t2, 0x4
  , (0x00331393, .SHIFTIOP (3, reg 6, reg 7, .SLLI))  -- 452: slli t2, t1, 0x3
  , (0x01fe6e33, .RTYPE (reg 31, reg 28, reg 28, .OR))  -- 456: or t3, t3, t6
  , (0x0edf7063, .BTYPE (224, reg 13, reg 30, .BGEU))  -- 460: bgeu t5, a3, 0x80003ba0 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x2ac>
  , (0x40700eb3, .RTYPE (reg 7, reg 0, reg 29, .SUB))  -- 464: neg t4, t2
  , (0x40660fb3, .RTYPE (reg 6, reg 12, reg 31, .SUB))  -- 468: sub t6, a2, t1
  , (0x018ef613, .ITYPE (24, reg 29, reg 12, .ANDI))  -- 472: andi a2, t4, 0x18
  , (0x01f58eb3, .RTYPE (reg 31, reg 11, reg 29, .ADD))  -- 476: add t4, a1, t6
  , (0x005e85b3, .RTYPE (reg 5, reg 29, reg 11, .ADD))  -- 480: add a1, t4, t0
  , (0x000e0f93, .ITYPE (0, reg 28, reg 31, .ADDI))  -- 484: mv t6, t3
  , (0xffc5ae03, .LOAD (0xffc, reg 11, reg 28, false, 4))  -- 488: lw t3, -0x4(a1)
  , (0x00cf95b3, .RTYPE (reg 12, reg 31, reg 11, .SLL))  -- 492: sll a1, t6, a2
  , (0x007e5fb3, .RTYPE (reg 7, reg 28, reg 31, .SRL))  -- 496: srl t6, t3, t2
  , (0x00588433, .RTYPE (reg 5, reg 17, reg 8, .ADD))  -- 500: add s0, a7, t0
  , (0xffc88893, .ITYPE (0xffc, reg 17, reg 17, .ADDI))  -- 504: addi a7, a7, -0x4
  , (0x00bfefb3, .RTYPE (reg 11, reg 31, reg 31, .OR))  -- 508: or t6, t6, a1
  ]

def part8 : Code :=
  [ (0x005885b3, .RTYPE (reg 5, reg 17, reg 11, .ADD))  -- 512: add a1, a7, t0
  , (0xfff42e23, .STORE (0xffc, reg 31, reg 8, 4))  -- 516: sw t6, -0x4(s0)
  , (0xffce8e93, .ITYPE (0xffc, reg 29, reg 29, .ADDI))  -- 520: addi t4, t4, -0x4
  , (0xfcbf6ae3, .BTYPE (0x1fd4, reg 11, reg 30, .BLTU))  -- 524: bltu t5, a1, 0x80003ad4 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x1e0>
  , (0x005e8eb3, .RTYPE (reg 5, reg 29, reg 29, .ADD))  -- 528: add t4, t4, t0
  , (0x09c0006f, .JAL (156, reg 0))  -- 532: j 0x80003ba4 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x2b0>
  , (0x0005c803, .LOAD (0, reg 11, reg 16, true, 1))  -- 536: lbu a6, 0x0(a1)
  , (0x01030023, .STORE (0, reg 16, reg 6, 1))  -- 540: sb a6, 0x0(t1)
  , (0x00100813, .ITYPE (1, reg 0, reg 16, .ADDI))  -- 544: li a6, 0x1
  , (0x0028f893, .ITYPE (2, reg 17, reg 17, .ANDI))  -- 548: andi a7, a7, 0x2
  , (0xee0884e3, .BTYPE (0x1ee8, reg 0, reg 17, .BEQ))  -- 552: beqz a7, 0x80003a04 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x110>
  , (0x010588b3, .RTYPE (reg 16, reg 11, reg 17, .ADD))  -- 556: add a7, a1, a6
  , (0x00089883, .LOAD (0, reg 17, reg 17, false, 2))  -- 560: lh a7, 0x0(a7)
  , (0x01030833, .RTYPE (reg 16, reg 6, reg 16, .ADD))  -- 564: add a6, t1, a6
  , (0x01181023, .STORE (0, reg 17, reg 16, 2))  -- 568: sh a7, 0x0(a6)
  , (0x00c12883, .LOAD (12, reg 2, reg 17, false, 4))  -- 572: lw a7, 0xc(sp)
  ]

def part9 : Code :=
  [ (0x00470393, .ITYPE (4, reg 14, reg 7, .ADDI))  -- 576: addi t2, a4, 0x4
  , (0x00329813, .SHIFTIOP (3, reg 5, reg 16, .SLLI))  -- 580: slli a6, t0, 0x3
  , (0x40558333, .RTYPE (reg 5, reg 11, reg 6, .SUB))  -- 584: sub t1, a1, t0
  , (0x02d3fa63, .BTYPE (52, reg 13, reg 7, .BGEU))  -- 588: bgeu t2, a3, 0x80003b74 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x280>
  , (0x410003b3, .RTYPE (reg 16, reg 0, reg 7, .SUB))  -- 592: neg t2, a6
  , (0x0183f393, .ITYPE (24, reg 7, reg 7, .ANDI))  -- 596: andi t2, t2, 0x18
  , (0x00088e13, .ITYPE (0, reg 17, reg 28, .ADDI))  -- 600: mv t3, a7
  , (0x00432883, .LOAD (4, reg 6, reg 17, false, 4))  -- 604: lw a7, 0x4(t1)
  , (0x010e5e33, .RTYPE (reg 16, reg 28, reg 28, .SRL))  -- 608: srl t3, t3, a6
  , (0x00430313, .ITYPE (4, reg 6, reg 6, .ADDI))  -- 612: addi t1, t1, 0x4
  , (0x00789eb3, .RTYPE (reg 7, reg 17, reg 29, .SLL))  -- 616: sll t4, a7, t2
  , (0x01ceee33, .RTYPE (reg 28, reg 29, reg 28, .OR))  -- 620: or t3, t4, t3
  , (0x00870e93, .ITYPE (8, reg 14, reg 29, .ADDI))  -- 624: addi t4, a4, 0x8
  , (0x01c72023, .STORE (0, reg 28, reg 14, 4))  -- 628: sw t3, 0x0(a4)
  , (0x00470713, .ITYPE (4, reg 14, reg 14, .ADDI))  -- 632: addi a4, a4, 0x4
  , (0xfcdeeee3, .BTYPE (0x1fdc, reg 13, reg 29, .BLTU))  -- 636: bltu t4, a3, 0x80003b4c <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x258>
  ]

def part10 : Code :=
  [ (0x00100393, .ITYPE (1, reg 0, reg 7, .ADDI))  -- 640: li t2, 0x1
  , (0x00010423, .STORE (8, reg 0, reg 2, 1))  -- 644: sb zero, 0x8(sp)
  , (0x00010323, .STORE (6, reg 0, reg 2, 1))  -- 648: sb zero, 0x6(sp)
  , (0x0c729063, .BTYPE (192, reg 7, reg 5, .BNE))  -- 652: bne t0, t2, 0x80003c40 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x34c>
  , (0x00000393, .ITYPE (0, reg 0, reg 7, .ADDI))  -- 656: li t2, 0x0
  , (0x00000293, .ITYPE (0, reg 0, reg 5, .ADDI))  -- 660: li t0, 0x0
  , (0x00000e93, .ITYPE (0, reg 0, reg 29, .ADDI))  -- 664: li t4, 0x0
  , (0x00810e13, .ITYPE (8, reg 2, reg 28, .ADDI))  -- 668: addi t3, sp, 0x8
  , (0x0015ff13, .ITYPE (1, reg 11, reg 30, .ANDI))  -- 672: andi t5, a1, 0x1
  , (0x0c0f1463, .BTYPE (200, reg 0, reg 30, .BNE))  -- 676: bnez t5, 0x80003c60 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x36c>
  , (0x0e00006f, .JAL (224, reg 0))  -- 680: j 0x80003c7c <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x388>
  , (0x00068593, .ITYPE (0, reg 13, reg 11, .ADDI))  -- 684: mv a1, a3
  , (0x00000613, .ITYPE (0, reg 0, reg 12, .ADDI))  -- 688: li a2, 0x0
  , (0x006e8eb3, .RTYPE (reg 6, reg 29, reg 29, .ADD))  -- 692: add t4, t4, t1
  , (0x00400893, .ITYPE (4, reg 0, reg 17, .ADDI))  -- 696: li a7, 0x4
  , (0x406882b3, .RTYPE (reg 6, reg 17, reg 5, .SUB))  -- 700: sub t0, a7, t1
  ]

def part11 : Code :=
  [ (0x01810893, .ITYPE (24, reg 2, reg 17, .ADDI))  -- 704: addi a7, sp, 0x18
  , (0x0068e8b3, .RTYPE (reg 6, reg 17, reg 17, .OR))  -- 708: or a7, a7, t1
  , (0x0012ff13, .ITYPE (1, reg 5, reg 30, .ANDI))  -- 712: andi t5, t0, 0x1
  , (0x00012c23, .STORE (24, reg 0, reg 2, 4))  -- 716: sw zero, 0x18(sp)
  , (0xffce8313, .ITYPE (0xffc, reg 29, reg 6, .ADDI))  -- 720: addi t1, t4, -0x4
  , (0x000f0863, .BTYPE (16, reg 0, reg 30, .BEQ))  -- 724: beqz t5, 0x80003bd8 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x2e4>
  , (0x00034603, .LOAD (0, reg 6, reg 12, true, 1))  -- 728: lbu a2, 0x0(t1)
  , (0x00c88023, .STORE (0, reg 12, reg 17, 1))  -- 732: sb a2, 0x0(a7)
  , (0x00100613, .ITYPE (1, reg 0, reg 12, .ADDI))  -- 736: li a2, 0x1
  , (0x0022f293, .ITYPE (2, reg 5, reg 5, .ANDI))  -- 740: andi t0, t0, 0x2
  , (0x00028a63, .BTYPE (20, reg 0, reg 5, .BEQ))  -- 744: beqz t0, 0x80003bf0 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x2fc>
  , (0x00c30333, .RTYPE (reg 12, reg 6, reg 6, .ADD))  -- 748: add t1, t1, a2
  , (0x00031283, .LOAD (0, reg 6, reg 5, false, 2))  -- 752: lh t0, 0x0(t1)
  , (0x00c88633, .RTYPE (reg 12, reg 17, reg 12, .ADD))  -- 756: add a2, a7, a2
  , (0x00561023, .STORE (0, reg 5, reg 12, 2))  -- 760: sh t0, 0x0(a2)
  , (0x01812603, .LOAD (24, reg 2, reg 12, false, 4))  -- 764: lw a2, 0x18(sp)
  ]

def part12 : Code :=
  [ (0x407008b3, .RTYPE (reg 7, reg 0, reg 17, .SUB))  -- 768: neg a7, t2
  , (0x0188f893, .ITYPE (24, reg 17, reg 17, .ANDI))  -- 772: andi a7, a7, 0x18
  , (0x011e18b3, .RTYPE (reg 17, reg 28, reg 17, .SLL))  -- 776: sll a7, t3, a7
  , (0x00765633, .RTYPE (reg 7, reg 12, reg 12, .SRL))  -- 780: srl a2, a2, t2
  , (0x01166633, .RTYPE (reg 17, reg 12, reg 12, .OR))  -- 784: or a2, a2, a7
  , (0xfec5ae23, .STORE (0xffc, reg 12, reg 11, 4))  -- 788: sw a2, -0x4(a1)
  , (0x010688b3, .RTYPE (reg 16, reg 13, reg 17, .ADD))  -- 792: add a7, a3, a6
  , (0x01070733, .RTYPE (reg 16, reg 14, reg 14, .ADD))  -- 796: add a4, a4, a6
  , (0x0037f613, .ITYPE (3, reg 15, reg 12, .ANDI))  -- 800: andi a2, a5, 0x3
  , (0x40c885b3, .RTYPE (reg 12, reg 17, reg 11, .SUB))  -- 804: sub a1, a7, a2
  , (0x0b15f263, .BTYPE (164, reg 17, reg 11, .BGEU))  -- 808: bgeu a1, a7, 0x80003cc0 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x3cc>
  , (0xfff70713, .ITYPE (0xfff, reg 14, reg 14, .ADDI))  -- 812: addi a4, a4, -0x1
  , (0x00074603, .LOAD (0, reg 14, reg 12, true, 1))  -- 816: lbu a2, 0x0(a4)
  , (0xfff88693, .ITYPE (0xfff, reg 17, reg 13, .ADDI))  -- 820: addi a3, a7, -0x1
  , (0xfec88fa3, .STORE (0xfff, reg 12, reg 17, 1))  -- 824: sb a2, -0x1(a7)
  , (0xfff70713, .ITYPE (0xfff, reg 14, reg 14, .ADDI))  -- 828: addi a4, a4, -0x1
  ]

def part13 : Code :=
  [ (0x00068893, .ITYPE (0, reg 13, reg 17, .ADDI))  -- 832: mv a7, a3
  , (0xfed5e6e3, .BTYPE (0x1fec, reg 13, reg 11, .BLTU))  -- 836: bltu a1, a3, 0x80003c24 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x330>
  , (0x0840006f, .JAL (132, reg 0))  -- 840: j 0x80003cc0 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x3cc>
  , (0x00434383, .LOAD (4, reg 6, reg 7, true, 1))  -- 844: lbu t2, 0x4(t1)
  , (0x00534283, .LOAD (5, reg 6, reg 5, true, 1))  -- 848: lbu t0, 0x5(t1)
  , (0x00710423, .STORE (8, reg 7, reg 2, 1))  -- 852: sb t2, 0x8(sp)
  , (0x00829293, .SHIFTIOP (8, reg 5, reg 5, .SLLI))  -- 856: slli t0, t0, 0x8
  , (0x00200e93, .ITYPE (2, reg 0, reg 29, .ADDI))  -- 860: li t4, 0x2
  , (0x00610e13, .ITYPE (6, reg 2, reg 28, .ADDI))  -- 864: addi t3, sp, 0x6
  , (0x0015ff13, .ITYPE (1, reg 11, reg 30, .ANDI))  -- 868: andi t5, a1, 0x1
  , (0x020f0063, .BTYPE (32, reg 0, reg 30, .BEQ))  -- 872: beqz t5, 0x80003c7c <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x388>
  , (0x01d30333, .RTYPE (reg 29, reg 6, reg 6, .ADD))  -- 876: add t1, t1, t4
  , (0x00434303, .LOAD (4, reg 6, reg 6, true, 1))  -- 880: lbu t1, 0x4(t1)
  , (0x006e0023, .STORE (0, reg 6, reg 28, 1))  -- 884: sb t1, 0x0(t3)
  , (0x00614303, .LOAD (6, reg 2, reg 6, true, 1))  -- 888: lbu t1, 0x6(sp)
  , (0x00814383, .LOAD (8, reg 2, reg 7, true, 1))  -- 892: lbu t2, 0x8(sp)
  ]

def part14 : Code :=
  [ (0x01031313, .SHIFTIOP (16, reg 6, reg 6, .SLLI))  -- 896: slli t1, t1, 0x10
  , (0x005362b3, .RTYPE (reg 5, reg 6, reg 5, .OR))  -- 900: or t0, t1, t0
  , (0x41000333, .RTYPE (reg 16, reg 0, reg 6, .SUB))  -- 904: neg t1, a6
  , (0x007282b3, .RTYPE (reg 7, reg 5, reg 5, .ADD))  -- 908: add t0, t0, t2
  , (0x01837313, .ITYPE (24, reg 6, reg 6, .ANDI))  -- 912: andi t1, t1, 0x18
  , (0x0108d833, .RTYPE (reg 16, reg 17, reg 16, .SRL))  -- 916: srl a6, a7, a6
  , (0x006298b3, .RTYPE (reg 6, reg 5, reg 17, .SLL))  -- 920: sll a7, t0, t1
  , (0x0108e833, .RTYPE (reg 16, reg 17, reg 16, .OR))  -- 924: or a6, a7, a6
  , (0x01072023, .STORE (0, reg 16, reg 14, 4))  -- 928: sw a6, 0x0(a4)
  , (0x00f585b3, .RTYPE (reg 15, reg 11, reg 11, .ADD))  -- 932: add a1, a1, a5
  , (0x00367613, .ITYPE (3, reg 12, reg 12, .ANDI))  -- 936: andi a2, a2, 0x3
  , (0x00c68733, .RTYPE (reg 12, reg 13, reg 14, .ADD))  -- 940: add a4, a3, a2
  , (0x00e6fe63, .BTYPE (28, reg 14, reg 13, .BGEU))  -- 944: bgeu a3, a4, 0x80003cc0 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x3cc>
  , (0x0005c703, .LOAD (0, reg 11, reg 14, true, 1))  -- 948: lbu a4, 0x0(a1)
  , (0xfff60613, .ITYPE (0xfff, reg 12, reg 12, .ADDI))  -- 952: addi a2, a2, -0x1
  , (0x00e68023, .STORE (0, reg 14, reg 13, 1))  -- 956: sb a4, 0x0(a3)
  ]

def part15 : Code :=
  [ (0x00168693, .ITYPE (1, reg 13, reg 13, .ADDI))  -- 960: addi a3, a3, 0x1
  , (0x00158593, .ITYPE (1, reg 11, reg 11, .ADDI))  -- 964: addi a1, a1, 0x1
  , (0xfe0616e3, .BTYPE (0x1fec, reg 0, reg 12, .BNE))  -- 968: bnez a2, 0x80003ca8 <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove+0x3b4>
  , (0x01c12403, .LOAD (28, reg 2, reg 8, false, 4))  -- 972: lw s0, 0x1c(sp)
  , (0x02010113, .ITYPE (32, reg 2, reg 2, .ADDI))  -- 976: addi sp, sp, 0x20
  , (0x00008067, .JALR (0, reg 1, reg 0))  -- 980: ret
  ]

def body : Code :=
  part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15

end Riscfree.RV32.Memmove
