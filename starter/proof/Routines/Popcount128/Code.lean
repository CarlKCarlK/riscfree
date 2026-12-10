import Riscfree.RV32.Decode
import Riscfree.RV32.CallContract
import Riscfree.RV32.DecodeFast

/-!
# Linked code of `popcount128`

Drafted by `just draft-table popcount128` from the linked QEMU executable.
`just prove` checks that these words are exactly the linked bytes, and
`linkedWordsDecode` below checks, in Lean's kernel, that Sail decodes each word
to the instruction written next to it. Neither check trusts the drafting
script or a disassembler.
-/

namespace Routines.Popcount128

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

-- Each word is a little-endian instruction from the linked symbol, with the
-- Sail AST its decoder returns. `zext.b a0, a1` is `andi a0, a1, 255`.
def instructions : List (BitVec 32 × instruction) :=
  [ (0x00000593, .ITYPE (0, reg 0, reg 11, .ADDI))  --   0: li a1, 0x0
  , (0x555556b7, .UTYPE (0x55555, reg 13, .LUI))  --   4: lui a3, 0x55555
  , (0x01050613, .ITYPE (16, reg 10, reg 12, .ADDI))  --   8: addi a2, a0, 0x10
  , (0x33333737, .UTYPE (0x33333, reg 14, .LUI))  --  12: lui a4, 0x33333
  , (0x55568693, .ITYPE (0x555, reg 13, reg 13, .ADDI))  --  16: addi a3, a3, 0x555
  , (0x33370713, .ITYPE (0x333, reg 14, reg 14, .ADDI))  --  20: addi a4, a4, 0x333
  , (0x0f0f17b7, .UTYPE (0xf0f1, reg 15, .LUI))  --  24: lui a5, 0xf0f1
  , (0x01010837, .UTYPE (0x1010, reg 16, .LUI))  --  28: lui a6, 0x1010
  , (0xf0f78793, .ITYPE (0xf0f, reg 15, reg 15, .ADDI))  --  32: addi a5, a5, -0xf1
  , (0x10180813, .ITYPE (0x101, reg 16, reg 16, .ADDI))  --  36: addi a6, a6, 0x101
  , (0x00052883, .LOAD (0, reg 10, reg 17, false, 4))  --  40: lw a7, 0x0(a0)
  , (0x00450513, .ITYPE (4, reg 10, reg 10, .ADDI))  --  44: addi a0, a0, 0x4
  , (0x0018d293, .SHIFTIOP (1, reg 17, reg 5, .SRLI))  --  48: srli t0, a7, 0x1
  , (0x00d2f2b3, .RTYPE (reg 13, reg 5, reg 5, .AND))  --  52: and t0, t0, a3
  , (0x405888b3, .RTYPE (reg 5, reg 17, reg 17, .SUB))  --  56: sub a7, a7, t0
  , (0x0028d293, .SHIFTIOP (2, reg 17, reg 5, .SRLI))  --  60: srli t0, a7, 0x2
  , (0x00e8f8b3, .RTYPE (reg 14, reg 17, reg 17, .AND))  --  64: and a7, a7, a4
  , (0x00e2f2b3, .RTYPE (reg 14, reg 5, reg 5, .AND))  --  68: and t0, t0, a4
  , (0x005888b3, .RTYPE (reg 5, reg 17, reg 17, .ADD))  --  72: add a7, a7, t0
  , (0x0048d293, .SHIFTIOP (4, reg 17, reg 5, .SRLI))  --  76: srli t0, a7, 0x4
  , (0x005888b3, .RTYPE (reg 5, reg 17, reg 17, .ADD))  --  80: add a7, a7, t0
  , (0x00f8f8b3, .RTYPE (reg 15, reg 17, reg 17, .AND))  --  84: and a7, a7, a5
  , (0x030888b3, .MUL (reg 16, reg 17, reg 17,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))  --  88: mul a7, a7, a6
  , (0x0188d893, .SHIFTIOP (24, reg 17, reg 17, .SRLI))  --  92: srli a7, a7, 0x18
  , (0x011585b3, .RTYPE (reg 17, reg 11, reg 11, .ADD))  --  96: add a1, a1, a7
  , (0xfcc512e3, .BTYPE (0x1fc4, reg 12, reg 10, .BNE))  -- 100: bne a0, a2, 40
  , (0x0ff5f513, .ITYPE (255, reg 11, reg 10, .ANDI))  -- 104: zext.b a0, a1
  , (0x00008067, .JALR (0, reg 1, reg 0))  -- 108: ret
  ]

-- Sail decodes `mul` only when `misa.M` is set.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem linkedWordsDecode : TableDecodes instructions := by
  intro state privilege landingPad misa misaRead multiply
  decode_table_fast instructions [privilege, landingPad, misaRead, multiply]

-- The program: this routine calls no helper.
def program : Program := { main := instructions }

theorem programDecodes : ProgramDecodes program :=
  ⟨linkedWordsDecode, by simp [program]⟩

-- The entry and load mappings of the pinned linked QEMU executable.
def linkedImage : ExecutableImage :=
  ⟨0x800004a8, program, none, [⟨0x80000000, 0x1a48⟩, ⟨0x80001a48, 0x38b⟩], []⟩

end Routines.Popcount128
