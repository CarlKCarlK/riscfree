import Riscfree.RV32.Steps
import PicoFV.RV32IM.RVSail.Opcodes.sll
import PicoFV.RV32IM.RVSail.Opcodes.srl
import PicoFV.RV32IM.RVSail.Opcodes.sra
import PicoFV.RV32IM.RVSail.Opcodes.srai

/-!
# Shifts by a register, and arithmetic right shift by an immediate

`sll`, `srl`, and `sra` shift by the low five bits of `rs2`
(`rightValue.toNat % 32`); the upper bits of `rs2` are ignored.
`sra` and `srai` are arithmetic: they fill vacated high bits with the sign
bit (`BitVec.sshiftRight`), while `srl` fills them with zeros (`>>>`).
The corner-case lemmas below state these facts directly.
-/

namespace Riscfree.RV32

namespace Shift

-- A register shift amount is the low five bits of the shift register.
theorem amountLowBits (rightValue : BitVec 32) :
    rightValue.toNat % 32 = (rightValue &&& 31#32).toNat := by
  rw [BitVec.toNat_and, show (31#32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

-- A register shift amount is always below 32, so the shift never clears the word.
theorem amountSmall (rightValue : BitVec 32) : rightValue.toNat % 32 < 32 :=
  Nat.mod_lt _ (by decide)

-- An arithmetic right shift keeps the sign bit.
theorem arithmeticKeepsSign (value : BitVec 32) (amount : Nat) :
    (value.sshiftRight amount).msb = value.msb :=
  BitVec.msb_sshiftRight

-- An arithmetic right shift is signed division by a power of two, rounding toward
-- negative infinity (`Int` shift).
theorem arithmeticToInt (value : BitVec 32) (amount : Nat) :
    (value.sshiftRight amount).toInt = value.toInt >>> amount :=
  BitVec.toInt_sshiftRight

-- An arithmetic right shift fills each vacated high bit with the sign bit.
theorem arithmeticSignFill (value : BitVec 32) (amount bit : Nat) (inWord : bit < 32)
    (vacated : 32 ≤ amount + bit) :
    (value.sshiftRight amount)[bit] = value.msb := by
  rw [BitVec.getElem_sshiftRight]
  simp [show ¬(amount + bit < 32) by omega]

-- A logical right shift fills each vacated high bit with zero.
theorem logicalZeroFill (value : BitVec 32) (amount bit : Nat) (inWord : bit < 32)
    (vacated : 32 ≤ amount + bit) :
    (value >>> amount)[bit] = false := by
  rw [BitVec.getElem_ushiftRight]
  exact BitVec.getLsbD_of_ge _ _ (by omega)

end Shift

namespace Step

open LeanRV32D LeanRV32D.Functions RV32IM

variable {S : Type} [RegisterView S] {base : BitVec 32} {frame : Machine} {state next : S}
  {word : BitVec 32}

theorem sll {left right dest : regidx} {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.RTYPE (right, left, dest, .SLL)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (leftValue <<< (rightValue.toNat % 32))) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := OpcodeSpec.RV32.execute_SLL_equiv
    ((OpcodeSpec.RV32.spec_SLL_hypotheses (r1 := left) (r2 := right) (rd := dest)).mpr
      ⟨syncReadPC state, leftRead, rightRead⟩)
  refine retire fetched decoded ?_ member writes
  simpa [OpcodeSpec.RV32.spec_SLL, operation_list_effect, operation_effect,
    writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

-- Logical right shift: vacated high bits are zero.
theorem srl {left right dest : regidx} {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.RTYPE (right, left, dest, .SRL)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (leftValue >>> (rightValue.toNat % 32))) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := OpcodeSpec.RV32.execute_SRL_equiv
    ((OpcodeSpec.RV32.spec_SRL_hypotheses (r1 := left) (r2 := right) (rd := dest)).mpr
      ⟨syncReadPC state, leftRead, rightRead⟩)
  refine retire fetched decoded ?_ member writes
  simpa [OpcodeSpec.RV32.spec_SRL, operation_list_effect, operation_effect,
    writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

-- Arithmetic right shift: vacated high bits copy the sign bit.
theorem sra {left right dest : regidx} {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.RTYPE (right, left, dest, .SRA)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest)
      (leftValue.sshiftRight (rightValue.toNat % 32))) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := OpcodeSpec.RV32.execute_SRA_equiv
    ((OpcodeSpec.RV32.spec_SRA_hypotheses (r1 := left) (r2 := right) (rd := dest)).mpr
      ⟨syncReadPC state, leftRead, rightRead⟩)
  refine retire fetched decoded ?_ member writes
  simpa [OpcodeSpec.RV32.spec_SRA, operation_list_effect, operation_effect,
    writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

-- Arithmetic right shift by an immediate. As for `srli`, the AST field is six
-- bits wide and the amount is taken modulo 32.
theorem srai {source dest : regidx} {shift : BitVec 6} {sourceValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.SHIFTIOP (shift, source, dest, .SRAI)) (sync base frame state))
    (sourceRead : read_xreg (regidx_to_fin source) (sync base frame state) =
      .ok sourceValue (sync base frame state))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (sourceValue.sshiftRight (shift % 32).toNat)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := OpcodeSpec.RV32.execute_SRAI_equiv
    ((OpcodeSpec.RV32.spec_SRAI_hypotheses (r1 := source) (rd := dest) (imm := shift)).mpr
      ⟨syncReadPC state, sourceRead⟩)
  refine retire fetched decoded ?_ member writes
  simpa [OpcodeSpec.RV32.spec_SRAI, operation_list_effect, operation_effect,
    writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

end Step

end Riscfree.RV32
