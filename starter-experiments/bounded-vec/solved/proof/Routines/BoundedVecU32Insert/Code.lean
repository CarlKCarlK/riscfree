import Routines.BoundedVec.PanicCode
import Riscfree.RV32.Memmove.Code

namespace Routines.BoundedVecU32Insert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

def instructions : List (BitVec 32 × instruction) :=
  [ (0xfe010113, .ITYPE (0xfe0, reg 2, reg 2, .ADDI))  --   0: addi sp, sp, -0x20
  , (0x00112e23, .STORE (28, reg 1, reg 2, 4))  --   4: sw ra, 0x1c(sp)
  , (0x00812c23, .STORE (24, reg 8, reg 2, 4))  --   8: sw s0, 0x18(sp)
  , (0x00912a23, .STORE (20, reg 9, reg 2, 4))  --  12: sw s1, 0x14(sp)
  , (0x01212823, .STORE (16, reg 18, reg 2, 4))  --  16: sw s2, 0x10(sp)
  , (0x01312623, .STORE (12, reg 19, reg 2, 4))  --  20: sw s3, 0xc(sp)
  , (0x00852983, .LOAD (8, reg 10, reg 19, false, 4))  --  24: lw s3, 0x8(a0)
  , (0x06b9e863, .BTYPE (112, reg 11, reg 19, .BLTU))  --  28: bltu s3, a1, 0x80003cc8 <bounded_vec_u32_insert+0x8c>
  , (0x00050493, .ITYPE (0, reg 10, reg 9, .ADDI))  --  32: mv s1, a0
  , (0x00060413, .ITYPE (0, reg 12, reg 8, .ADDI))  --  36: mv s0, a2
  , (0x00452503, .LOAD (4, reg 10, reg 10, false, 4))  --  40: lw a0, 0x4(a0)
  , (0x00a99663, .BTYPE (12, reg 10, reg 19, .BNE))  --  44: bne s3, a0, 0x80003c74 <bounded_vec_u32_insert+0x38>
  , (0x00100513, .ITYPE (1, reg 0, reg 10, .ADDI))  --  48: li a0, 0x1
  , (0x0380006f, .JAL (56, reg 0))  --  52: j 0x80003ca8 <bounded_vec_u32_insert+0x6c>
  , (0x0004a903, .LOAD (0, reg 9, reg 18, false, 4))  --  56: lw s2, 0x0(s1)
  , (0x00259513, .SHIFTIOP (2, reg 11, reg 10, .SLLI))  --  60: slli a0, a1, 0x2
  , (0x00a90933, .RTYPE (reg 10, reg 18, reg 18, .ADD))  --  64: add s2, s2, a0
  , (0x40b98633, .RTYPE (reg 11, reg 19, reg 12, .SUB))  --  68: sub a2, s3, a1
  , (0x00490513, .ITYPE (4, reg 18, reg 10, .ADDI))  --  72: addi a0, s2, 0x4
  , (0x00261613, .SHIFTIOP (2, reg 12, reg 12, .SLLI))  --  76: slli a2, a2, 0x2
  , (0x00090593, .ITYPE (0, reg 18, reg 11, .ADDI))  --  80: mv a1, s2
  , (0x00000097, .UTYPE (0, reg 1, .AUIPC))  --  84: auipc ra, 0x0
  , (0x064080e7, .JALR (100, reg 1, reg 1))  --  88: jalr 0x64(ra) <memmove>
  , (0x00000513, .ITYPE (0, reg 0, reg 10, .ADDI))  --  92: li a0, 0x0
  , (0x00198993, .ITYPE (1, reg 19, reg 19, .ADDI))  --  96: addi s3, s3, 0x1
  , (0x00892023, .STORE (0, reg 8, reg 18, 4))  -- 100: sw s0, 0x0(s2)
  , (0x0134a423, .STORE (8, reg 19, reg 9, 4))  -- 104: sw s3, 0x8(s1)
  , (0x00040593, .ITYPE (0, reg 8, reg 11, .ADDI))  -- 108: mv a1, s0
  , (0x01c12083, .LOAD (28, reg 2, reg 1, false, 4))  -- 112: lw ra, 0x1c(sp)
  , (0x01812403, .LOAD (24, reg 2, reg 8, false, 4))  -- 116: lw s0, 0x18(sp)
  , (0x01412483, .LOAD (20, reg 2, reg 9, false, 4))  -- 120: lw s1, 0x14(sp)
  , (0x01012903, .LOAD (16, reg 2, reg 18, false, 4))  -- 124: lw s2, 0x10(sp)
  , (0x00c12983, .LOAD (12, reg 2, reg 19, false, 4))  -- 128: lw s3, 0xc(sp)
  , (0x02010113, .ITYPE (32, reg 2, reg 2, .ADDI))  -- 132: addi sp, sp, 0x20
  , (0x00008067, .JALR (0, reg 1, reg 0))  -- 136: ret
  , (0x80004537, .UTYPE (0x80004, reg 10, .LUI))  -- 140: lui a0, 0x80004
  , (0x24f50513, .ITYPE (0x24f, reg 10, reg 10, .ADDI))  -- 144: addi a0, a0, 0x24f
  , (0x80004637, .UTYPE (0x80004, reg 12, .LUI))  -- 148: lui a2, 0x80004
  , (0x27860613, .ITYPE (0x278, reg 12, reg 12, .ADDI))  -- 152: addi a2, a2, 0x278
  , (0x05100593, .ITYPE (81, reg 0, reg 11, .ADDI))  -- 156: li a1, 0x51
  , (0xfffff097, .UTYPE (0xfffff, reg 1, .AUIPC))  -- 160: auipc ra, 0xfffff
  , (0xfec080e7, .JALR (0xfec, reg 1, reg 1))  -- 164: jalr -0x14(ra) <_RNvNtCsfdHVUBLYipf_4core9panicking9panic_fmt>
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
   [⟨0xb8, memmoveShim⟩,
    ⟨-0x4b4, Memmove.body⟩,
    ⟨-0xf74, panicFmt⟩,
    ⟨-0x3ad0, handler⟩]⟩

def linkedImage : ExecutableImage :=
  ⟨0x80003c3c, program, none, [⟨0x80000000, 0x3cfc⟩, ⟨0x80003cfc, 0x58c⟩]⟩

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

end Routines.BoundedVecU32Insert
