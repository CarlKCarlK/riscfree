import InstructionTests.ConcreteOriginalRecursiveCode
import Routines.Popcount128.ConcreteWitness

namespace Riscfree.RV32.Concrete.OriginalRecursive

open LeanRV32D LeanRV32D.Functions RV32IM Routines.Popcount128

def words (address : BitVec 32) : BitVec 32 :=
  if address = ConcreteWitness.inputPointer then 2 else 0

def initial : Initial := ConcreteWitness.initial image words

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
theorem execution : ∃ final, Prefix 0x2000 57
    initial.machine final ∧
    final.regs.get? Register.x2 = some 0x4fa0 := by
  refine' ⟨_, _, _⟩
  rotate_left
  · concrete_run 57 using initial, programDecodes
  · apply (readReg_succ (reg := Register.x2)).mp
    exact syncRead (S := Snapshot) _ (index := 2) (by decide)

theorem noCertificate : IncorrectCall Spec image := by
  have caller := ConcreteWitness.admissible image words [] (by concrete_layout)
  obtain ⟨endpoint, trace, observed⟩ := execution
  apply trace.rejectVerifiedStack caller
  rintro ⟨sp, read, low, _⟩
  have same := Option.some.inj (read.symm.trans observed)
  subst sp
  exact (by decide : ¬ (StackRange.below 0x5000 Spec.stackBudget).low ≤ (0x4fa0#32).toNat) low

end Riscfree.RV32.Concrete.OriginalRecursive
