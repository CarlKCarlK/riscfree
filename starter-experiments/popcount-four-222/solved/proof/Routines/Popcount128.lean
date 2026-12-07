import Routines.Popcount128.Code
import Routines.Popcount128.ConcreteWitness

/-! The four-222 input reaches a checked return of zero through the linked
`memcmp` helper. Each of the four words contains six one bits. -/

namespace Routines.Popcount128

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Concrete

namespace Counterexample

def initial : Initial :=
  ConcreteWitness.initial linkedImage (fun _ => 222)

def expected : BitVec 32 :=
  BitVec.ofNat 32 ((222#32 ++ 222#32 ++ 222#32 ++ 222#32).cpop.toNat)

theorem expectedCount : expected = 24 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
theorem execution : ∃ final,
    Prefix initial.resume 130 initial.machine final ∧
      final.regs.get? Register.PC = some initial.resume ∧
      final.regs.get? Register.x10 = some 0 := by
  refine' ⟨_, _, _⟩
  rotate_left
  · concrete_run 130 using initial, programDecodes
  · constructor
    · exact pcAt _
    · apply (readReg_succ (reg := Register.x10)).mp
      exact syncRead (S := Snapshot) _ (index := 10) (by decide)

end Counterexample

/-- The linked routine returns zero on four words of 222, whose population
count is 24. -/
theorem popcount128Incorrect : IncorrectCall Spec linkedImage := by
  have caller := ConcreteWitness.admissible linkedImage (fun _ => 222) [] (by concrete_layout)
  obtain ⟨endpoint, trace, returned, observed⟩ := Counterexample.execution
  apply trace.rejectVerifiedReturn caller returned
  change ¬ endpoint.regs.get? Register.x10 = some Counterexample.expected
  rw [observed, Counterexample.expectedCount]
  decide

end Routines.Popcount128
