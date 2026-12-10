import Riscfree.RV32.Decode
import Riscfree.RV32.CallContract
import Riscfree.RV32.DecodeFast

/-!
# Linked code of `popcount128`

Drafted by `just draft-table popcount128` from the linked QEMU executable.
`just prove` checks that these words are exactly the linked bytes, and
`linkedWordsDecode` below checks, in Lean's kernel, that Sail decodes each
word to the instruction written next to it. Neither check trusts the
drafting script or a disassembler.

The routine recurses on itself: it shifts the 128-bit input right by one
word-group-of-four and calls `popcount128` again, adding the low bit of the
original value to the recursive result. The `auipc`/`jalr` pair at byte
offset 104 targets byte offset 0, the routine's own first instruction, which
the linked-byte checker accepts as a resolved recursive call.
-/

namespace Routines.Popcount128

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

-- Each word is a little-endian instruction from the linked symbol, with the
-- Sail AST its decoder returns. `zext.b a0, a0` is `andi a0, a0, 255`.
def instructions : List (BitVec 32 × instruction) :=
  [ (0xfe010113, .ITYPE (0xfe0, reg 2, reg 2, .ADDI))  --   0: addi sp, sp, -0x20
  , (0x00112e23, .STORE (28, reg 1, reg 2, 4))  --   4: sw ra, 0x1c(sp)
  , (0x00812c23, .STORE (24, reg 8, reg 2, 4))  --   8: sw s0, 0x18(sp)
  , (0x00052403, .LOAD (0, reg 10, reg 8, false, 4))  --  12: lw s0, 0x0(a0)
  , (0x00452583, .LOAD (4, reg 10, reg 11, false, 4))  --  16: lw a1, 0x4(a0)
  , (0x00852603, .LOAD (8, reg 10, reg 12, false, 4))  --  20: lw a2, 0x8(a0)
  , (0x00c52503, .LOAD (12, reg 10, reg 10, false, 4))  --  24: lw a0, 0xc(a0)
  , (0x00a5e6b3, .RTYPE (reg 10, reg 11, reg 13, .OR))  --  28: or a3, a1, a0
  , (0x00c46733, .RTYPE (reg 12, reg 8, reg 14, .OR))  --  32: or a4, s0, a2
  , (0x00d766b3, .RTYPE (reg 13, reg 14, reg 13, .OR))  --  36: or a3, a4, a3
  , (0x06068063, .BTYPE (96, reg 0, reg 13, .BEQ))  --  40: beqz a3, 0x80000530 <popcount128+0x88>
  , (0x00165693, .SHIFTIOP (1, reg 12, reg 13, .SRLI))  --  44: srli a3, a2, 0x1
  , (0x01f51713, .SHIFTIOP (31, reg 10, reg 14, .SLLI))  --  48: slli a4, a0, 0x1f
  , (0x0015d793, .SHIFTIOP (1, reg 11, reg 15, .SRLI))  --  52: srli a5, a1, 0x1
  , (0x01f61613, .SHIFTIOP (31, reg 12, reg 12, .SLLI))  --  56: slli a2, a2, 0x1f
  , (0x00e6e6b3, .RTYPE (reg 14, reg 13, reg 13, .OR))  --  60: or a3, a3, a4
  , (0x00c7e633, .RTYPE (reg 12, reg 15, reg 12, .OR))  --  64: or a2, a5, a2
  , (0x00145713, .SHIFTIOP (1, reg 8, reg 14, .SRLI))  --  68: srli a4, s0, 0x1
  , (0x01f59593, .SHIFTIOP (31, reg 11, reg 11, .SLLI))  --  72: slli a1, a1, 0x1f
  , (0x00b765b3, .RTYPE (reg 11, reg 14, reg 11, .OR))  --  76: or a1, a4, a1
  , (0x00155513, .SHIFTIOP (1, reg 10, reg 10, .SRLI))  --  80: srli a0, a0, 0x1
  , (0x00b12023, .STORE (0, reg 11, reg 2, 4))  --  84: sw a1, 0x0(sp)
  , (0x00c12223, .STORE (4, reg 12, reg 2, 4))  --  88: sw a2, 0x4(sp)
  , (0x00d12423, .STORE (8, reg 13, reg 2, 4))  --  92: sw a3, 0x8(sp)
  , (0x00a12623, .STORE (12, reg 10, reg 2, 4))  --  96: sw a0, 0xc(sp)
  , (0x00010513, .ITYPE (0, reg 2, reg 10, .ADDI))  -- 100: mv a0, sp
  , (0x00000097, .UTYPE (0, reg 1, .AUIPC))  -- 104: auipc ra, 0x0
  , (0xf98080e7, .JALR (0xf98, reg 1, reg 1))  -- 108: jalr -0x68(ra) <popcount128>
  , (0x01710593, .ITYPE (23, reg 2, reg 11, .ADDI))  -- 112: addi a1, sp, 0x17
  , (0x00a10ba3, .STORE (23, reg 10, reg 2, 1))  -- 116: sb a0, 0x17(sp)
  , (0x01714503, .LOAD (23, reg 2, reg 10, true, 1))  -- 120: lbu a0, 0x17(sp)
  , (0x00147413, .ITYPE (1, reg 8, reg 8, .ANDI))  -- 124: andi s0, s0, 0x1
  , (0x00850533, .RTYPE (reg 8, reg 10, reg 10, .ADD))  -- 128: add a0, a0, s0
  , (0x0080006f, .JAL (8, reg 0))  -- 132: j 0x80000534 <popcount128+0x8c>
  , (0x00000513, .ITYPE (0, reg 0, reg 10, .ADDI))  -- 136: li a0, 0x0
  , (0x0ff57513, .ITYPE (255, reg 10, reg 10, .ANDI))  -- 140: zext.b a0, a0
  , (0x01c12083, .LOAD (28, reg 2, reg 1, false, 4))  -- 144: lw ra, 0x1c(sp)
  , (0x01812403, .LOAD (24, reg 2, reg 8, false, 4))  -- 148: lw s0, 0x18(sp)
  , (0x02010113, .ITYPE (32, reg 2, reg 2, .ADDI))  -- 152: addi sp, sp, 0x20
  , (0x00008067, .JALR (0, reg 1, reg 0))  -- 156: ret
  ]

-- Sail decodes `mul` only when `misa.M` is set; this table does not use
-- `mul`, but every decoding theorem in this project takes the same premises.
theorem linkedWordsDecode : TableDecodes instructions := by
  intro state privilege landingPad misa misaRead multiply
  decode_table_fast instructions [privilege, landingPad, misaRead, multiply]

-- The program: this routine calls no helper. Its one recursive call targets
-- its own first instruction, which the linked-byte checker resolves as a
-- self-call, not a helper image.
def program : Program := { main := instructions }

theorem programDecodes : ProgramDecodes program :=
  ⟨linkedWordsDecode, by simp [program]⟩

-- The entry and load mappings of the pinned linked QEMU executable.
def linkedImage : ExecutableImage :=
  ⟨0x800004a8, program, none, [⟨0x80000000, 0x1a78⟩, ⟨0x80001a78, 0x38b⟩], []⟩

end Routines.Popcount128
