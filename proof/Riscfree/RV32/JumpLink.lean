import Riscfree.RV32.Steps

namespace Riscfree.RV32.Step

open LeanRV32D LeanRV32D.Functions RV32IM

private theorem alignedBitClear (address : BitVec 32) (aligned : address % 4 = 0)
    (bit : Nat) (low : bit < 2) : address[bit]'(by omega) = false := by
  have divisible := congrArg BitVec.toNat aligned
  change address.toNat % 2 ^ 2 = 0 at divisible
  have masked := Nat.testBit_mod_two_pow address.toNat 2 bit
  rw [divisible] at masked
  simpa [low, BitVec.getElem_eq_testBit_toNat] using masked.symm

/-- Jump to the aligned PC-relative target and write the fall-through address
to a tracked link register. -/
theorem jalLink {S : Type} [RegisterView S] {base : BitVec 32} {frame : Machine}
    {state next : S} {word : BitVec 32} {imm : BitVec 21} {dest : regidx}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.JAL (imm, dest)) (sync base frame state))
    (misaRead : Sail.readReg Register.misa (sync base frame state) = .ok misa (sync base frame state))
    (aligned : (base + RegisterView.pc state + imm.signExtend 32) % 4 = 0)
    (member : regidx_to_fin dest ∈ tracked S)
    (pcNext : RegisterView.pc next = RegisterView.pc state + imm.signExtend 32)
    (agree : ∀ other ∈ tracked S, RegisterView.value next other =
      if other = regidx_to_fin dest then base + RegisterView.pc state + 4#32
      else RegisterView.value state other) :
    step (sync base frame state) = some (sync base frame next) := by
  refine retireTo fetched decoded ?_ member pcNext agree
  rw [← BitVec.add_assoc, PureSpec.RV32.execute_JAL_pure_equiv
    ⟨imm, regidx_to_fin dest, base + RegisterView.pc state⟩ dest (syncReadPC state) misaRead]
  have low := alignedBitClear _ aligned 0 (by decide)
  have nextBit := alignedBitClear _ aligned 1 (by decide)
  simp [PureSpec.RV32.execute_JAL_pure, low, nextBit, writeReg_state_success,
    write_xreg, writeX, nonzeroIndex member]

end Riscfree.RV32.Step
