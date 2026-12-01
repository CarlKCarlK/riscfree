import Riscfree.RV32.Steps
import PicoFV.RV32IM.RVSail.Opcodes.mulh
import PicoFV.RV32IM.RVSail.Opcodes.mulhsu
import PicoFV.RV32IM.RVSail.Opcodes.mulhu

/-!
# High-word multiplies: MULH, MULHSU, and MULHU

The RISC-V M extension's `mulh`, `mulhsu`, and `mulhu` write the upper 32 bits
of the 64-bit product of `rs1` and `rs2`. They differ only in how each operand
is read: `mulh` reads both as signed, `mulhsu` reads `rs1` as signed and `rs2`
as unsigned, and `mulhu` reads both as unsigned.

`mulhWord`, `mulhsuWord`, and `mulhuWord` state that meaning on integers and
naturals. The upper word of a two's-complement product `product` is
`⌊product / 2^32⌋ mod 2^32`. Lean's `/` on `Int` is Euclidean division, which
equals floor division for the positive divisor `2^32`, and `BitVec.ofInt 32`
reduces modulo `2^32`. Each word is proved equal to Pico FV's
`execute_MUL_pure`, and the step theorems write the word.

The proofs avoid Pico FV's `combine_MUL_MULH` lemmas, which use `bv_decide`.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

/-- `mulh`: the upper word of the product of two signed operands. -/
def mulhWord (left right : BitVec 32) : BitVec 32 :=
  BitVec.ofInt 32 ((left.toInt * right.toInt) / 2 ^ 32)

/-- `mulhsu`: the upper word of the product of signed `left` (`rs1`) and unsigned
`right` (`rs2`). -/
def mulhsuWord (left right : BitVec 32) : BitVec 32 :=
  BitVec.ofInt 32 ((left.toInt * right.toNat) / 2 ^ 32)

/-- `mulhu`: the upper word of the product of two unsigned operands. The product
is less than `2^64`, so its upper word is below `2^32`. -/
def mulhuWord (left right : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 ((left.toNat * right.toNat) / 2 ^ 32)

-- Bits 63..32 of a 64-bit integer image are the floor quotient by `2^32`.
private theorem upperWordOfInt (product : Int) :
    BitVec.extractLsb 63 32 (BitVec.ofInt 64 product) = BitVec.ofInt 32 (product / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]
  omega

private theorem signExtendWide (value : BitVec 32) :
    value.signExtend 64 = BitVec.ofInt 64 value.toInt := by
  apply BitVec.eq_of_toInt_eq
  have upper := value.toInt_lt
  have lower := value.le_toInt
  rw [BitVec.toInt_signExtend, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le (by simp; omega) (by simp; omega),
    Int.bmod_eq_of_le (by simp; omega) (by simp; omega)]

private theorem zeroExtendWide (value : BitVec 32) :
    value.setWidth 64 = BitVec.ofNat 64 value.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

-- Pico's signed-by-signed upper multiply is `mulhWord`.
theorem mulhMatchesPico (left right : BitVec 32) :
    execute_MUL_pure left right .MULH = mulhWord left right := by
  have wide : left.signExtend 64 * right.signExtend 64 =
      BitVec.ofInt 64 (left.toInt * right.toInt) := by
    rw [signExtendWide, signExtendWide, BitVec.ofInt_mul]
  simp [execute_MUL_pure, BitVec.extend, wide, upperWordOfInt, mulhWord]

-- Pico's signed-by-unsigned upper multiply is `mulhsuWord`.
theorem mulhsuMatchesPico (left right : BitVec 32) :
    execute_MUL_pure left right .MULHSU = mulhsuWord left right := by
  have wide : left.signExtend 64 * right.setWidth 64 =
      BitVec.ofInt 64 (left.toInt * right.toNat) := by
    rw [signExtendWide, zeroExtendWide, ← BitVec.ofInt_natCast, BitVec.ofInt_mul]
  simp [execute_MUL_pure, BitVec.extend, wide, upperWordOfInt, mulhsuWord]

-- Pico's unsigned-by-unsigned upper multiply is `mulhuWord`.
theorem mulhuMatchesPico (left right : BitVec 32) :
    execute_MUL_pure left right .MULHU = mulhuWord left right := by
  have wide : left.setWidth 64 * right.setWidth 64 =
      BitVec.ofNat 64 (left.toNat * right.toNat) := by
    rw [zeroExtendWide, zeroExtendWide, BitVec.ofNat_mul]
  have bounded : left.toNat * right.toNat < 2 ^ 32 * 2 ^ 32 :=
    Nat.mul_lt_mul'' left.isLt right.isLt
  apply BitVec.eq_of_toNat_eq
  simp [execute_MUL_pure, BitVec.extend, wide, mulhuWord, Nat.shiftRight_eq_div_pow]
  generalize left.toNat * right.toNat = product at *
  omega

namespace Step

variable {S : Type} [RegisterView S] {base : BitVec 32} {frame : Machine} {state next : S}
  {word : BitVec 32}

-- `mulh rd, rs1, rs2`: `left` is `rs1` and `right` is `rs2`, both signed.
theorem mulh {left right dest : regidx} {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.MUL (right, left, dest,
        { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Signed }))
        (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (mulhWord leftValue rightValue)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := OpcodeSpec.RV32.execute_MULH_equiv
    ((OpcodeSpec.RV32.spec_MULH_hypotheses (r1 := left) (r2 := right) (rd := dest)).mpr
      ⟨syncReadPC state, leftRead, rightRead⟩)
  refine retire fetched decoded ?_ member writes
  simpa [OpcodeSpec.RV32.spec_MULH, operation_list_effect, operation_effect, mulhMatchesPico,
    writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

-- `mulhsu rd, rs1, rs2`: `left` is `rs1`, signed; `right` is `rs2`, unsigned.
theorem mulhsu {left right dest : regidx} {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.MUL (right, left, dest,
        { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Unsigned }))
        (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (mulhsuWord leftValue rightValue)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := OpcodeSpec.RV32.execute_MULHSU_equiv
    ((OpcodeSpec.RV32.spec_MULHSU_hypotheses (r1 := left) (r2 := right) (rd := dest)).mpr
      ⟨syncReadPC state, leftRead, rightRead⟩)
  refine retire fetched decoded ?_ member writes
  simpa [OpcodeSpec.RV32.spec_MULHSU, operation_list_effect, operation_effect, mulhsuMatchesPico,
    writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

-- `mulhu rd, rs1, rs2`: `left` is `rs1` and `right` is `rs2`, both unsigned.
theorem mulhu {left right dest : regidx} {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.MUL (right, left, dest,
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
        (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (mulhuWord leftValue rightValue)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := OpcodeSpec.RV32.execute_MULHU_equiv
    ((OpcodeSpec.RV32.spec_MULHU_hypotheses (r1 := left) (r2 := right) (rd := dest)).mpr
      ⟨syncReadPC state, leftRead, rightRead⟩)
  refine retire fetched decoded ?_ member writes
  simpa [OpcodeSpec.RV32.spec_MULHU, operation_list_effect, operation_effect, mulhuMatchesPico,
    writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

end Step

end Riscfree.RV32
