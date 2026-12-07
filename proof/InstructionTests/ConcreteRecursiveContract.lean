import InstructionTests.ConcreteRecursiveRun

namespace Riscfree.RV32.Concrete.Recursive

open LeanRV32D LeanRV32D.Functions RV32IM Routines.Popcount128

theorem noCertificate : IncorrectCall Spec image := by
  have caller := Routines.Popcount128.ConcreteWitness.admissible image (fun _ => 222) [] (by concrete_layout)
  obtain ⟨endpoint, trace, observed⟩ := execution
  apply trace.rejectVerifiedStack caller
  rintro ⟨sp, read, low, _⟩
  have same := Option.some.inj (read.symm.trans observed)
  subst sp
  exact (by decide : ¬ (StackRange.below 0x5000 Spec.stackBudget).low ≤ (0x4fb0#32).toNat) low

end Riscfree.RV32.Concrete.Recursive
