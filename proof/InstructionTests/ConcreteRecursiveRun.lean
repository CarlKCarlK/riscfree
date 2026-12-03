import Riscfree.RV32.Concrete
import InstructionTests.ConcreteRecursiveCode

namespace Riscfree.RV32.Concrete.Recursive

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

def initial : Snapshot :=
  ⟨0x80001c9c, fun register =>
    if register = 1 then 0x2000 else if register = 2 then 0x5000 else if register = 10 then 0x3000 else 0⟩

def data : List (Nat × BitVec 32) := [(0x3000, 222), (0x3004, 222), (0x3008, 222), (0x300c, 222)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
theorem execution : ∃ final,
    Prefix 0x2000 34 (sync 0 (Witness.machine code data [] 0x80001bfc) initial) final ∧
      final.regs.get? Register.x2 = some 0x4fb0 := by
  refine' ⟨_, _, _⟩
  rotate_left
  · concrete_run 34 from 0x80001bfc using code, decodes
  · apply (readReg_succ (reg := Register.x2)).mp
    exact syncRead (S := Snapshot) _ (index := 2) (by decide)

theorem stackBudgetExceeded {images policy count final}
    (call : CallResult images (StackRange.below 0x5000 64) policy 0x2000 count
      (sync 0 (Witness.machine code data [] 0x80001bfc) initial) final) : False := by
  obtain ⟨endpoint, trace, observed⟩ := execution
  apply trace.stackViolation _ call.trace call.returnPC
  rintro ⟨sp, read, low, _⟩
  have same := Option.some.inj (read.symm.trans observed)
  subst sp
  exact (by decide : ¬ (StackRange.below 0x5000 64).low ≤ (0x4fb0#32).toNat) low

end Riscfree.RV32.Concrete.Recursive
