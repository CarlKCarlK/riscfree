import Riscfree.RV32.Decode
import Riscfree.RV32.CallContract
import Riscfree.RV32.DecodeFast

/-!
# Linked code of `popcount128`

Drafted by `just draft-table popcount128` and `just draft-table memcmp` from
the linked QEMU executable. `just prove` checks that these words are exactly
the linked bytes, and the decoding theorems below check, in Lean's kernel,
that Sail decodes each word to the instruction written next to it. Neither
check trusts the drafting script or a disassembler.

The routine compares the input with a 16-byte constant (four words of 222)
by calling the linked `memcmp`.
-/

namespace Routines.Popcount128

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

-- Each word is a little-endian instruction from the linked symbol, with the
-- Sail AST its decoder returns. `zext.b a0, a0` is `andi a0, a0, 255`.
def instructions : List (BitVec 32 × instruction) :=
  [ (0xff010113, .ITYPE (0xff0, reg 2, reg 2, .ADDI))  --   0: addi sp, sp, -0x10
  , (0x00112623, .STORE (12, reg 1, reg 2, 4))  --   4: sw ra, 0xc(sp)
  , (0x00812423, .STORE (8, reg 8, reg 2, 4))  --   8: sw s0, 0x8(sp)
  , (0x00050413, .ITYPE (0, reg 10, reg 8, .ADDI))  --  12: mv s0, a0
  , (0x800025b7, .UTYPE (0x80002, reg 11, .LUI))  --  16: lui a1, 0x80002
  , (0xaac58593, .ITYPE (0xaac, reg 11, reg 11, .ADDI))  --  20: addi a1, a1, -0x554
  , (0x01000613, .ITYPE (16, reg 0, reg 12, .ADDI))  --  24: li a2, 0x10
  , (0x00001097, .UTYPE (1, reg 1, .AUIPC))  --  28: auipc ra, 0x1
  , (0x3cc080e7, .JALR (0x3cc, reg 1, reg 1))  --  32: jalr 0x3cc(ra) <memcmp>
  , (0x06050663, .BTYPE (108, reg 0, reg 10, .BEQ))  --  36: beqz a0, 0x80000538 <popcount128+0x90>
  , (0x00000513, .ITYPE (0, reg 0, reg 10, .ADDI))  --  40: li a0, 0x0
  , (0x01040593, .ITYPE (16, reg 8, reg 11, .ADDI))  --  44: addi a1, s0, 0x10
  , (0x55555637, .UTYPE (0x55555, reg 12, .LUI))  --  48: lui a2, 0x55555
  , (0x333336b7, .UTYPE (0x33333, reg 13, .LUI))  --  52: lui a3, 0x33333
  , (0x55560613, .ITYPE (0x555, reg 12, reg 12, .ADDI))  --  56: addi a2, a2, 0x555
  , (0x33368693, .ITYPE (0x333, reg 13, reg 13, .ADDI))  --  60: addi a3, a3, 0x333
  , (0x0f0f1737, .UTYPE (0xf0f1, reg 14, .LUI))  --  64: lui a4, 0xf0f1
  , (0x010107b7, .UTYPE (0x1010, reg 15, .LUI))  --  68: lui a5, 0x1010
  , (0xf0f70713, .ITYPE (0xf0f, reg 14, reg 14, .ADDI))  --  72: addi a4, a4, -0xf1
  , (0x10178793, .ITYPE (0x101, reg 15, reg 15, .ADDI))  --  76: addi a5, a5, 0x101
  , (0x00042803, .LOAD (0, reg 8, reg 16, false, 4))  --  80: lw a6, 0x0(s0)
  , (0x00440413, .ITYPE (4, reg 8, reg 8, .ADDI))  --  84: addi s0, s0, 0x4
  , (0x00185893, .SHIFTIOP (1, reg 16, reg 17, .SRLI))  --  88: srli a7, a6, 0x1
  , (0x00c8f8b3, .RTYPE (reg 12, reg 17, reg 17, .AND))  --  92: and a7, a7, a2
  , (0x41180833, .RTYPE (reg 17, reg 16, reg 16, .SUB))  --  96: sub a6, a6, a7
  , (0x00285893, .SHIFTIOP (2, reg 16, reg 17, .SRLI))  -- 100: srli a7, a6, 0x2
  , (0x00d87833, .RTYPE (reg 13, reg 16, reg 16, .AND))  -- 104: and a6, a6, a3
  , (0x00d8f8b3, .RTYPE (reg 13, reg 17, reg 17, .AND))  -- 108: and a7, a7, a3
  , (0x01180833, .RTYPE (reg 17, reg 16, reg 16, .ADD))  -- 112: add a6, a6, a7
  , (0x00485893, .SHIFTIOP (4, reg 16, reg 17, .SRLI))  -- 116: srli a7, a6, 0x4
  , (0x01180833, .RTYPE (reg 17, reg 16, reg 16, .ADD))  -- 120: add a6, a6, a7
  , (0x00e87833, .RTYPE (reg 14, reg 16, reg 16, .AND))  -- 124: and a6, a6, a4
  , (0x02f80833, .MUL (reg 15, reg 16, reg 16, { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))  -- 128: mul a6, a6, a5
  , (0x01885813, .SHIFTIOP (24, reg 16, reg 16, .SRLI))  -- 132: srli a6, a6, 0x18
  , (0x01050533, .RTYPE (reg 16, reg 10, reg 10, .ADD))  -- 136: add a0, a0, a6
  , (0xfcb412e3, .BTYPE (0x1fc4, reg 11, reg 8, .BNE))  -- 140: bne s0, a1, 0x800004f8 <popcount128+0x50>
  , (0x0ff57513, .ITYPE (255, reg 10, reg 10, .ANDI))  -- 144: zext.b a0, a0
  , (0x00c12083, .LOAD (12, reg 2, reg 1, false, 4))  -- 148: lw ra, 0xc(sp)
  , (0x00812403, .LOAD (8, reg 2, reg 8, false, 4))  -- 152: lw s0, 0x8(sp)
  , (0x01010113, .ITYPE (16, reg 2, reg 2, .ADDI))  -- 156: addi sp, sp, 0x10
  , (0x00008067, .JALR (0, reg 1, reg 0))  -- 160: ret
  ]

-- The linked `memcmp`, at byte offset 0x13e8 from `popcount128`.
def memcmpInstructions : List (BitVec 32 × instruction) :=
  [ (0x02060063, .BTYPE (32, reg 0, reg 12, .BEQ))  --   0: beqz a2, 0x800018b0 <memcmp+0x20>
  , (0x00054683, .LOAD (0, reg 10, reg 13, true, 1))  --   4: lbu a3, 0x0(a0)
  , (0x0005c703, .LOAD (0, reg 11, reg 14, true, 1))  --   8: lbu a4, 0x0(a1)
  , (0x00e69e63, .BTYPE (28, reg 14, reg 13, .BNE))  --  12: bne a3, a4, 0x800018b8 <memcmp+0x28>
  , (0xfff60613, .ITYPE (0xfff, reg 12, reg 12, .ADDI))  --  16: addi a2, a2, -0x1
  , (0x00158593, .ITYPE (1, reg 11, reg 11, .ADDI))  --  20: addi a1, a1, 0x1
  , (0x00150513, .ITYPE (1, reg 10, reg 10, .ADDI))  --  24: addi a0, a0, 0x1
  , (0xfe0614e3, .BTYPE (0x1fe8, reg 0, reg 12, .BNE))  --  28: bnez a2, 0x80001894 <memcmp+0x4>
  , (0x00000513, .ITYPE (0, reg 0, reg 10, .ADDI))  --  32: li a0, 0x0
  , (0x00008067, .JALR (0, reg 1, reg 0))  --  36: ret
  , (0x40e68533, .RTYPE (reg 14, reg 13, reg 10, .SUB))  --  40: sub a0, a3, a4
  , (0x00008067, .JALR (0, reg 1, reg 0))  --  44: ret
  ]

-- Sail decodes `mul` only when `misa.M` is set.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem linkedWordsDecode : TableDecodes instructions := by
  intro state privilege landingPad misa misaRead multiply
  decode_table_fast instructions [privilege, landingPad, misaRead, multiply]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem memcmpWordsDecode : TableDecodes memcmpInstructions := by
  intro state privilege landingPad misa misaRead multiply
  decode_table_fast memcmpInstructions [privilege, landingPad, misaRead, multiply]

-- The program: the routine and the `memcmp` it calls.
def program : Program := { main := instructions, helpers := [⟨0x13e8, memcmpInstructions⟩] }

theorem programDecodes : ProgramDecodes program := by
  refine ⟨linkedWordsDecode, ?_⟩
  intro helper member
  simp only [program, List.mem_singleton] at member
  subst member
  exact memcmpWordsDecode

-- The `.riscfree_constants` section: the four little-endian words of 222.
def constantPool : ConstantData :=
  ⟨0x80001aac, [0xde, 0, 0, 0, 0xde, 0, 0, 0, 0xde, 0, 0, 0, 0xde, 0, 0, 0]⟩

-- The entry and load mappings of the pinned linked QEMU executable.
def linkedImage : ExecutableImage :=
  ⟨0x800004a8, program, some constantPool, [⟨0x80000000, 0x1aac⟩, ⟨0x80001aac, 0x39b⟩], []⟩

end Routines.Popcount128
