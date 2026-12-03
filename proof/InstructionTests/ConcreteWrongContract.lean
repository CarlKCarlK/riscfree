import InstructionTests.ConcreteWrongRun

namespace Riscfree.RV32.Concrete.Wrong

open LeanRV32D LeanRV32D.Functions RV32IM Routines.Popcount128

theorem noCertificate : IncorrectCall Spec image := by
  have caller := Routines.Popcount128.ConcreteWitness.admissible image (fun _ => 222) [] (by concrete_layout)
  obtain ⟨endpoint, trace, returned, observed⟩ := execution
  apply trace.rejectVerifiedReturn caller returned
  change ¬ endpoint.regs.get? Register.x10 = some expected
  rw [observed, expectedCount]
  decide

-- The registry checker must reject this narrower theorem, even though it is true.
theorem noZeroCertificate : ¬ VerifiedCall Spec image 0 :=
  noCertificate 0

end Riscfree.RV32.Concrete.Wrong
