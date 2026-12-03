import Riscfree.RV32.Decode
import Riscfree.RV32.CallContract

namespace Riscfree.RV32.Concrete.Recursive

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

def firstText : Code :=
  [ (0x08058c63, .BTYPE (152, reg 0, reg 11, .BEQ))  --   0: beqz a1, 0x80001c94 <count_words+0x98>
  , (0xff010113, .ITYPE (0xff0, reg 2, reg 2, .ADDI))  --   4: addi sp, sp, -0x10
  , (0x00112623, .STORE (12, reg 1, reg 2, 4))  --   8: sw ra, 0xc(sp)
  , (0x00812423, .STORE (8, reg 8, reg 2, 4))  --  12: sw s0, 0x8(sp)
  , (0x00050413, .ITYPE (0, reg 10, reg 8, .ADDI))  --  16: mv s0, a0
  , (0x00450513, .ITYPE (4, reg 10, reg 10, .ADDI))  --  20: addi a0, a0, 0x4
  , (0xfff58593, .ITYPE (0xfff, reg 11, reg 11, .ADDI))  --  24: addi a1, a1, -0x1
  , (0x00000097, .UTYPE (0, reg 1, .AUIPC))  --  28: auipc ra, 0x0
  , (0xfe4080e7, .JALR (0xfe4, reg 1, reg 1))  --  32: jalr -0x1c(ra) <count_words>
  , (0x00042583, .LOAD (0, reg 8, reg 11, false, 4))  --  36: lw a1, 0x0(s0)
  , (0x55555637, .UTYPE (0x55555, reg 12, .LUI))  --  40: lui a2, 0x55555
  , (0x55560613, .ITYPE (0x555, reg 12, reg 12, .ADDI))  --  44: addi a2, a2, 0x555
  , (0x0015d693, .SHIFTIOP (1, reg 11, reg 13, .SRLI))  --  48: srli a3, a1, 0x1
  , (0x00c6f633, .RTYPE (reg 12, reg 13, reg 12, .AND))  --  52: and a2, a3, a2
  , (0x333336b7, .UTYPE (0x33333, reg 13, .LUI))  --  56: lui a3, 0x33333
  , (0x40c585b3, .RTYPE (reg 12, reg 11, reg 11, .SUB))  --  60: sub a1, a1, a2
  , (0x33368613, .ITYPE (0x333, reg 13, reg 12, .ADDI))  --  64: addi a2, a3, 0x333
  , (0x0025d693, .SHIFTIOP (2, reg 11, reg 13, .SRLI))  --  68: srli a3, a1, 0x2
  , (0x00c5f5b3, .RTYPE (reg 12, reg 11, reg 11, .AND))  --  72: and a1, a1, a2
  , (0x00c6f633, .RTYPE (reg 12, reg 13, reg 12, .AND))  --  76: and a2, a3, a2
  , (0x00c585b3, .RTYPE (reg 12, reg 11, reg 11, .ADD))  --  80: add a1, a1, a2
  , (0x0045d613, .SHIFTIOP (4, reg 11, reg 12, .SRLI))  --  84: srli a2, a1, 0x4
  , (0x0f0f16b7, .UTYPE (0xf0f1, reg 13, .LUI))  --  88: lui a3, 0xf0f1
  , (0x00c585b3, .RTYPE (reg 12, reg 11, reg 11, .ADD))  --  92: add a1, a1, a2
  , (0xf0f68613, .ITYPE (0xf0f, reg 13, reg 12, .ADDI))  --  96: addi a2, a3, -0xf1
  , (0x010106b7, .UTYPE (0x1010, reg 13, .LUI))  -- 100: lui a3, 0x1010
  , (0x00c5f5b3, .RTYPE (reg 12, reg 11, reg 11, .AND))  -- 104: and a1, a1, a2
  , (0x10168613, .ITYPE (0x101, reg 13, reg 12, .ADDI))  -- 108: addi a2, a3, 0x101
  , (0x02c585b3, .MUL (reg 12, reg 11, reg 11, { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))  -- 112: mul a1, a1, a2
  , (0x00a12223, .STORE (4, reg 10, reg 2, 4))  -- 116: sw a0, 0x4(sp)
  , (0x00410513, .ITYPE (4, reg 2, reg 10, .ADDI))  -- 120: addi a0, sp, 0x4
  , (0x00412503, .LOAD (4, reg 2, reg 10, false, 4))  -- 124: lw a0, 0x4(sp)
  , (0x0185d593, .SHIFTIOP (24, reg 11, reg 11, .SRLI))  -- 128: srli a1, a1, 0x18
  , (0x00b50533, .RTYPE (reg 11, reg 10, reg 10, .ADD))  -- 132: add a0, a0, a1
  , (0x00c12083, .LOAD (12, reg 2, reg 1, false, 4))  -- 136: lw ra, 0xc(sp)
  , (0x00812403, .LOAD (8, reg 2, reg 8, false, 4))  -- 140: lw s0, 0x8(sp)
  , (0x01010113, .ITYPE (16, reg 2, reg 2, .ADDI))  -- 144: addi sp, sp, 0x10
  , (0x00008067, .JALR (0, reg 1, reg 0))  -- 148: ret
  , (0x00000513, .ITYPE (0, reg 0, reg 10, .ADDI))  -- 152: li a0, 0x0
  , (0x00008067, .JALR (0, reg 1, reg 0))  -- 156: ret
  ]

def secondText : Code :=
  [ (0xff010113, .ITYPE (0xff0, reg 2, reg 2, .ADDI))  --   0: addi sp, sp, -0x10
  , (0x00112623, .STORE (12, reg 1, reg 2, 4))  --   4: sw ra, 0xc(sp)
  , (0x00400593, .ITYPE (4, reg 0, reg 11, .ADDI))  --   8: li a1, 0x4
  , (0x00000097, .UTYPE (0, reg 1, .AUIPC))  --  12: auipc ra, 0x0
  , (0xf54080e7, .JALR (0xf54, reg 1, reg 1))  --  16: jalr -0xac(ra) <count_words>
  , (0x0ff57513, .ITYPE (255, reg 10, reg 10, .ANDI))  --  20: zext.b a0, a0
  , (0x00c12083, .LOAD (12, reg 2, reg 1, false, 4))  --  24: lw ra, 0xc(sp)
  , (0x01010113, .ITYPE (16, reg 2, reg 2, .ADDI))  --  28: addi sp, sp, 0x10
  , (0x00008067, .JALR (0, reg 1, reg 0))  --  32: ret
  ]

def code : Code := firstText ++ secondText

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem decodes : TableDecodes code := by
  intro state privilege landingPad misa misaRead multiply
  unfold code
  rw [List.forall_mem_append]
  constructor
  · decode_table firstText [privilege, landingPad, misaRead, multiply]
  · decode_table secondText [privilege, landingPad, misaRead, multiply]

def image : ExecutableImage where
  entry := 0x80001c9c
  program := ⟨secondText, [⟨-0xa0, firstText⟩]⟩
  constants := none
  reserved := [⟨0x80000000, 0x1cc0⟩, ⟨0x80001cc0, 0x2df⟩]

theorem programDecodes : ProgramDecodes image.program := by
  refine ⟨?_, ?_⟩
  · intro state privilege landingPad misa misaRead multiply entry member
    exact decodes state privilege landingPad misaRead multiply entry (List.mem_append.mpr (Or.inr member))
  · intro helper member
    simp only [image, List.mem_singleton] at member
    subst helper
    intro state privilege landingPad misa misaRead multiply entry member
    exact decodes state privilege landingPad misaRead multiply entry (List.mem_append.mpr (Or.inl member))

end Riscfree.RV32.Concrete.Recursive
