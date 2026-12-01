import Riscfree.RV32.Steps
import PicoFV.RV32IM.RVSail.Opcodes.div
import PicoFV.RV32IM.RVSail.Opcodes.divu
import PicoFV.RV32IM.RVSail.Opcodes.rem
import PicoFV.RV32IM.RVSail.Opcodes.remu

/-!
# Division and remainder: DIV, DIVU, REM, and REMU

The RISC-V M extension divides `rs1` (the dividend, `left` here) by `rs2` (the
divisor, `right`). Signed division rounds toward zero (`Int.tdiv`), and the
signed remainder takes the sign of the dividend (`Int.tmod`). Division never
traps; the ISA manual fixes the results of the two corner cases:

| case                         | `div`    | `divu`       | `rem`    | `remu`   |
|------------------------------|----------|--------------|----------|----------|
| divisor `0`                  | `-1`     | `2^32 - 1`   | dividend | dividend |
| `-2^31 / -1` (signed only)   | `-2^31`  | —            | `0`      | —        |

`divWord`, `divuWord`, `remWord`, and `remuWord` spell out those cases before
the general formula, so a reader can check them against the table. (For the
signed overflow case the general formula gives the same words, but the
definitions do not rely on that.) Each word is proved equal to Pico FV's
`execute_DIV_REM_pure`, and the step theorems write the word.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

/-- `div`: signed quotient rounded toward zero, with the RISC-V corner cases. -/
def divWord (left right : BitVec 32) : BitVec 32 :=
  if right = 0 then BitVec.allOnes 32
  else if left = BitVec.intMin 32 ∧ right = BitVec.allOnes 32 then BitVec.intMin 32
  else BitVec.ofInt 32 (left.toInt.tdiv right.toInt)

/-- `rem`: signed remainder with the dividend's sign, with the RISC-V corner cases. -/
def remWord (left right : BitVec 32) : BitVec 32 :=
  if right = 0 then left
  else if left = BitVec.intMin 32 ∧ right = BitVec.allOnes 32 then 0
  else BitVec.ofInt 32 (left.toInt.tmod right.toInt)

/-- `divu`: unsigned quotient, all ones for a zero divisor. -/
def divuWord (left right : BitVec 32) : BitVec 32 :=
  if right = 0 then BitVec.allOnes 32 else BitVec.ofNat 32 (left.toNat / right.toNat)

/-- `remu`: unsigned remainder, the dividend for a zero divisor. -/
def remuWord (left right : BitVec 32) : BitVec 32 :=
  if right = 0 then left else BitVec.ofNat 32 (left.toNat % right.toNat)

/-! ## Corner cases -/

theorem divByZero (left : BitVec 32) : divWord left 0 = 0xffffffff := by
  simp [divWord]

theorem divuByZero (left : BitVec 32) : divuWord left 0 = 0xffffffff := by
  simp [divuWord]

theorem remByZero (left : BitVec 32) : remWord left 0 = left := by
  simp [remWord]

theorem remuByZero (left : BitVec 32) : remuWord left 0 = left := by
  simp [remuWord]

theorem divOverflow : divWord 0x80000000 0xffffffff = 0x80000000 := by
  decide

theorem remOverflow : remWord 0x80000000 0xffffffff = 0 := by
  decide

/-! ## Quotient and remainder recombine to the dividend, for every input -/

theorem divAddRem (left right : BitVec 32) : divWord left right * right + remWord left right = left := by
  unfold divWord remWord
  split_ifs with divisorZero overflow
  · simp [divisorZero]
  · obtain ⟨rfl, rfl⟩ := overflow
    decide
  · have recombined : BitVec.ofInt 32 (left.toInt.tdiv right.toInt) * BitVec.ofInt 32 right.toInt +
        BitVec.ofInt 32 (left.toInt.tmod right.toInt) = BitVec.ofInt 32 left.toInt := by
      rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add, Int.tdiv_mul_add_tmod]
    simpa only [BitVec.ofInt_toInt] using recombined

theorem divuAddRemu (left right : BitVec 32) :
    divuWord left right * right + remuWord left right = left := by
  unfold divuWord remuWord
  split_ifs with divisorZero
  · simp [divisorZero]
  · have recombined : BitVec.ofNat 32 (left.toNat / right.toNat) * BitVec.ofNat 32 right.toNat +
        BitVec.ofNat 32 (left.toNat % right.toNat) = BitVec.ofNat 32 left.toNat := by
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.div_add_mod']
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using recombined

/-! ## Agreement with Pico FV -/

private theorem toIntZero {value : BitVec 32} : value.toInt = 0 ↔ value = 0 := by
  rw [← BitVec.toInt_inj (y := 0)]; rfl

private theorem toIntIntMin {value : BitVec 32} : value.toInt = -2 ^ 31 ↔ value = BitVec.intMin 32 := by
  rw [← BitVec.toInt_inj (y := BitVec.intMin 32)]; rfl

private theorem toIntAllOnes {value : BitVec 32} : value.toInt = -1 ↔ value = BitVec.allOnes 32 := by
  rw [← BitVec.toInt_inj (y := BitVec.allOnes 32)]; rfl

private theorem toNatZero {value : BitVec 32} : value.toNat = 0 ↔ value = 0 := by
  rw [← BitVec.toNat_inj (y := 0)]; rfl

theorem divMatchesPico (left right : BitVec 32) :
    (execute_DIV_REM_pure left right .DRS).1 = divWord left right := by
  simp only [execute_DIV_REM_pure, execute_DIV_REM_pure_int, divWord, toIntZero, toIntIntMin,
    toIntAllOnes, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> rfl

theorem remMatchesPico (left right : BitVec 32) :
    (execute_DIV_REM_pure left right .DRS).2 = remWord left right := by
  simp only [execute_DIV_REM_pure, execute_DIV_REM_pure_int, remWord]
  split_ifs with divisorZero overflow
  · simp [divisorZero]
  · obtain ⟨rfl, rfl⟩ := overflow
    rfl
  · rfl

theorem divuMatchesPico (left right : BitVec 32) :
    (execute_DIV_REM_pure left right .DRU).1 = divuWord left right := by
  simp only [execute_DIV_REM_pure, execute_DIV_REM_pure_int, divuWord, Int.natCast_eq_zero,
    toNatZero]
  split_ifs <;> rfl

theorem remuMatchesPico (left right : BitVec 32) :
    (execute_DIV_REM_pure left right .DRU).2 = remuWord left right := by
  simp only [execute_DIV_REM_pure, execute_DIV_REM_pure_int, remuWord]
  split_ifs with divisorZero
  · subst divisorZero
    exact BitVec.eq_of_toNat_eq (by simp)
  · rfl

/-! ## Steps -/

namespace Step

variable {S : Type} [RegisterView S] {base : BitVec 32} {frame : Machine} {state next : S}
  {word : BitVec 32}

-- `div rd, rs1, rs2`: `left` is the dividend `rs1` and `right` the divisor `rs2`.
theorem div {left right dest : regidx} {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.DIV (right, left, dest, false)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (divWord leftValue rightValue)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := OpcodeSpec.RV32.execute_DIV_equiv
    ((OpcodeSpec.RV32.spec_DIV_hypotheses (r1 := left) (r2 := right) (rd := dest)).mpr
      ⟨syncReadPC state, leftRead, rightRead⟩)
  refine retire fetched decoded ?_ member writes
  simpa [OpcodeSpec.RV32.spec_DIV, operation_list_effect, operation_effect, divMatchesPico,
    writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

-- `divu rd, rs1, rs2`: `left` is the dividend `rs1` and `right` the divisor `rs2`.
theorem divu {left right dest : regidx} {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.DIV (right, left, dest, true)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (divuWord leftValue rightValue)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := OpcodeSpec.RV32.execute_DIVU_equiv
    ((OpcodeSpec.RV32.spec_DIVU_hypotheses (r1 := left) (r2 := right) (rd := dest)).mpr
      ⟨syncReadPC state, leftRead, rightRead⟩)
  refine retire fetched decoded ?_ member writes
  simpa [OpcodeSpec.RV32.spec_DIVU, operation_list_effect, operation_effect, divuMatchesPico,
    writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

-- `rem rd, rs1, rs2`: `left` is the dividend `rs1` and `right` the divisor `rs2`.
theorem rem {left right dest : regidx} {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.REM (right, left, dest, false)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (remWord leftValue rightValue)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := OpcodeSpec.RV32.execute_REM_equiv
    ((OpcodeSpec.RV32.spec_REM_hypotheses (r1 := left) (r2 := right) (rd := dest)).mpr
      ⟨syncReadPC state, leftRead, rightRead⟩)
  refine retire fetched decoded ?_ member writes
  simpa [OpcodeSpec.RV32.spec_REM, operation_list_effect, operation_effect, remMatchesPico,
    writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

-- `remu rd, rs1, rs2`: `left` is the dividend `rs1` and `right` the divisor `rs2`.
theorem remu {left right dest : regidx} {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.REM (right, left, dest, true)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (remuWord leftValue rightValue)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := OpcodeSpec.RV32.execute_REMU_equiv
    ((OpcodeSpec.RV32.spec_REMU_hypotheses (r1 := left) (r2 := right) (rd := dest)).mpr
      ⟨syncReadPC state, leftRead, rightRead⟩)
  refine retire fetched decoded ?_ member writes
  simpa [OpcodeSpec.RV32.spec_REMU, operation_list_effect, operation_effect, remuMatchesPico,
    writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

end Step

end Riscfree.RV32
