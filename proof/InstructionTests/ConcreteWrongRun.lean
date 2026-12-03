import Routines.Popcount128.ConcreteWitness
import InstructionTests.ConcreteWrongCode

namespace Riscfree.RV32.Concrete.Wrong

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

def initial : Initial :=
  Routines.Popcount128.ConcreteWitness.initial image (fun _ => 222)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
theorem execution : ∃ final,
    Prefix 0x2000 130 initial.machine final ∧
      final.regs.get? Register.PC = some 0x2000 ∧ final.regs.get? Register.x10 = some 0 := by
  refine' ⟨_, _, _⟩
  rotate_left
  · concrete_run 130 using initial, programDecodes
  · constructor
    · exact pcAt _
    · apply (readReg_succ (reg := Register.x10)).mp
      exact syncRead (S := Snapshot) _ (index := 10) (by decide)

def expected : BitVec 32 :=
  BitVec.ofNat 32 ((222#32 ++ 222#32 ++ 222#32 ++ 222#32).cpop.toNat)

theorem expectedCount : expected = 24 := by decide +kernel

theorem wrongResult {images range policy count final}
    (call : CallResult images range policy 0x2000 count
      initial.machine final) :
    final.regs.get? Register.x10 ≠ some expected := by
  obtain ⟨endpoint, trace, atResume, observed⟩ := execution
  have same := trace.returnUnique atResume call.trace call.returnPC
  rw [← same, observed, expectedCount]
  decide

end Riscfree.RV32.Concrete.Wrong
