import Routines.BoundedVec.PanicCode
import Riscfree.RV32.Memmove.Code

namespace Routines.BoundedVecPairInsert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

def instructions : List (BitVec 32 × instruction) :=
  [ (0xfe010113, .ITYPE (0xfe0, reg 2, reg 2, .ADDI))  --   0: addi sp, sp, -0x20
  , (0x00112e23, .STORE (28, reg 1, reg 2, 4))  --   4: sw ra, 0x1c(sp)
  , (0x00812c23, .STORE (24, reg 8, reg 2, 4))  --   8: sw s0, 0x18(sp)
  , (0x00912a23, .STORE (20, reg 9, reg 2, 4))  --  12: sw s1, 0x14(sp)
  , (0x01212823, .STORE (16, reg 18, reg 2, 4))  --  16: sw s2, 0x10(sp)
  , (0x01312623, .STORE (12, reg 19, reg 2, 4))  --  20: sw s3, 0xc(sp)
  , (0x01412423, .STORE (8, reg 20, reg 2, 4))  --  24: sw s4, 0x8(sp)
  , (0x01512223, .STORE (4, reg 21, reg 2, 4))  --  28: sw s5, 0x4(sp)
  , (0x0085aa83, .LOAD (8, reg 11, reg 21, false, 4))  --  32: lw s5, 0x8(a1)
  , (0x08cae663, .BTYPE (140, reg 12, reg 21, .BLTU))  --  36: bltu s5, a2, 0x80003c10 <bounded_vec_pair_insert+0xb0>
  , (0x00070493, .ITYPE (0, reg 14, reg 9, .ADDI))  --  40: mv s1, a4
  , (0x00068913, .ITYPE (0, reg 13, reg 18, .ADDI))  --  44: mv s2, a3
  , (0x00058993, .ITYPE (0, reg 11, reg 19, .ADDI))  --  48: mv s3, a1
  , (0x00050413, .ITYPE (0, reg 10, reg 8, .ADDI))  --  52: mv s0, a0
  , (0x0045a503, .LOAD (4, reg 11, reg 10, false, 4))  --  56: lw a0, 0x4(a1)
  , (0x00aa9a63, .BTYPE (20, reg 10, reg 21, .BNE))  --  60: bne s5, a0, 0x80003bb0 <bounded_vec_pair_insert+0x50>
  , (0x01242223, .STORE (4, reg 18, reg 8, 4))  --  64: sw s2, 0x4(s0)
  , (0x00942423, .STORE (8, reg 9, reg 8, 4))  --  68: sw s1, 0x8(s0)
  , (0x00100513, .ITYPE (1, reg 0, reg 10, .ADDI))  --  72: li a0, 0x1
  , (0x03c0006f, .JAL (60, reg 0))  --  76: j 0x80003be8 <bounded_vec_pair_insert+0x88>
  , (0x0009aa03, .LOAD (0, reg 19, reg 20, false, 4))  --  80: lw s4, 0x0(s3)
  , (0x00361513, .SHIFTIOP (3, reg 12, reg 10, .SLLI))  --  84: slli a0, a2, 0x3
  , (0x00aa0a33, .RTYPE (reg 10, reg 20, reg 20, .ADD))  --  88: add s4, s4, a0
  , (0x40ca8633, .RTYPE (reg 12, reg 21, reg 12, .SUB))  --  92: sub a2, s5, a2
  , (0x008a0513, .ITYPE (8, reg 20, reg 10, .ADDI))  --  96: addi a0, s4, 0x8
  , (0x00361613, .SHIFTIOP (3, reg 12, reg 12, .SLLI))  -- 100: slli a2, a2, 0x3
  , (0x000a0593, .ITYPE (0, reg 20, reg 11, .ADDI))  -- 104: mv a1, s4
  , (0x00000097, .UTYPE (0, reg 1, .AUIPC))  -- 108: auipc ra, 0x0
  , (0x128080e7, .JALR (0x128, reg 1, reg 1))  -- 112: jalr 0x128(ra) <memmove>
  , (0x00000513, .ITYPE (0, reg 0, reg 10, .ADDI))  -- 116: li a0, 0x0
  , (0x001a8a93, .ITYPE (1, reg 21, reg 21, .ADDI))  -- 120: addi s5, s5, 0x1
  , (0x012a2023, .STORE (0, reg 18, reg 20, 4))  -- 124: sw s2, 0x0(s4)
  , (0x009a2223, .STORE (4, reg 9, reg 20, 4))  -- 128: sw s1, 0x4(s4)
  , (0x0159a423, .STORE (8, reg 21, reg 19, 4))  -- 132: sw s5, 0x8(s3)
  , (0x00a42023, .STORE (0, reg 10, reg 8, 4))  -- 136: sw a0, 0x0(s0)
  , (0x01c12083, .LOAD (28, reg 2, reg 1, false, 4))  -- 140: lw ra, 0x1c(sp)
  , (0x01812403, .LOAD (24, reg 2, reg 8, false, 4))  -- 144: lw s0, 0x18(sp)
  , (0x01412483, .LOAD (20, reg 2, reg 9, false, 4))  -- 148: lw s1, 0x14(sp)
  , (0x01012903, .LOAD (16, reg 2, reg 18, false, 4))  -- 152: lw s2, 0x10(sp)
  , (0x00c12983, .LOAD (12, reg 2, reg 19, false, 4))  -- 156: lw s3, 0xc(sp)
  , (0x00812a03, .LOAD (8, reg 2, reg 20, false, 4))  -- 160: lw s4, 0x8(sp)
  , (0x00412a83, .LOAD (4, reg 2, reg 21, false, 4))  -- 164: lw s5, 0x4(sp)
  , (0x02010113, .ITYPE (32, reg 2, reg 2, .ADDI))  -- 168: addi sp, sp, 0x20
  , (0x00008067, .JALR (0, reg 1, reg 0))  -- 172: ret
  , (0x80004537, .UTYPE (0x80004, reg 10, .LUI))  -- 176: lui a0, 0x80004
  , (0x24f50513, .ITYPE (0x24f, reg 10, reg 10, .ADDI))  -- 180: addi a0, a0, 0x24f
  , (0x80004637, .UTYPE (0x80004, reg 12, .LUI))  -- 184: lui a2, 0x80004
  , (0x27860613, .ITYPE (0x278, reg 12, reg 12, .ADDI))  -- 188: addi a2, a2, 0x278
  , (0x05100593, .ITYPE (81, reg 0, reg 11, .ADDI))  -- 192: li a1, 0x51
  , (0xfffff097, .UTYPE (0xfffff, reg 1, .AUIPC))  -- 196: auipc ra, 0xfffff
  , (0x0a4080e7, .JALR (164, reg 1, reg 1))  -- 200: jalr 0xa4(ra) <_RNvNtCsfdHVUBLYipf_4core9panicking9panic_fmt>
  ]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem linkedWordsDecode : TableDecodes instructions := by
  intro state privilege landingPad misa misaRead multiply
  decode_table instructions [privilege, landingPad, misaRead, multiply]

/-- The routine and every image a checked control transfer can reach: the
memmove shim and body, and the panic path to the canonical trap. -/
def program : Program :=
  ⟨instructions,
   [⟨0x194, memmoveShim⟩,
    ⟨-0x3d8, Memmove.body⟩,
    ⟨-0xe98, panicFmt⟩,
    ⟨-0x39f4, handler⟩]⟩

def linkedImage : ExecutableImage :=
  ⟨0x80003b60, program, none, [⟨0x80000000, 0x3cfc⟩, ⟨0x80003cfc, 0x58c⟩]⟩

theorem programDecodes : TrapProgramDecodes program := by
  have ordinary (code : Code) (decodes : TableDecodes code) : TrapTableDecodes code :=
    fun state privilege landingPad _ misaRead multiply entry member =>
      Or.inr (decodes state privilege landingPad misaRead multiply entry member)
  refine ⟨ordinary _ linkedWordsDecode, ?_⟩
  intro helper member
  simp only [program, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ordinary _ memmoveShimDecodes
  · exact ordinary _ Memmove.bodyDecodes
  · exact ordinary _ panicFmtDecodes
  · exact handlerDecodes

end Routines.BoundedVecPairInsert
