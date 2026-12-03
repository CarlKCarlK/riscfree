import Riscfree.RV32.Concrete
import InstructionTests.ConcreteWrongCode

namespace Riscfree.RV32.Concrete.Wrong

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

def initial : Snapshot :=
  ⟨0x80001bfc, fun register =>
    if register = 1 then 0x2000 else if register = 2 then 0x5000 else if register = 10 then 0x3000 else 0⟩

def data : List (Nat × BitVec 32) :=
  [(0x3000, 222), (0x3004, 222), (0x3008, 222), (0x300c, 222),
    (0x80001cd0, 222), (0x80001cd4, 222), (0x80001cd8, 222), (0x80001cdc, 222)]

-- Tie the memory used by the execution proof to the ELF-checked constant pool.
theorem constantPoolBytes (index : Fin 16) :
    let pool := image.constants.getD ⟨0, []⟩
    (Witness.machine code data [] 0x80001bfc).mem[pool.address + index.val]? =
      (pool.bytes[index.val]?).map (fun byte => BitVec.ofNat 8 byte.toNat) := by
  dsimp only
  fin_cases index <;> simp only [Witness.machine, wordMemoryGet] <;> rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
theorem execution : ∃ final,
    Prefix 0x2000 130 (sync 0 (Witness.machine code data [] 0x80001bfc) initial) final ∧
      final.regs.get? Register.PC = some 0x2000 ∧ final.regs.get? Register.x10 = some 0 := by
  refine' ⟨_, _, _⟩
  rotate_left
  · concrete_run 130 from 0x80001bfc using code, decodes
  · constructor
    · exact pcAt _
    · apply (readReg_succ (reg := Register.x10)).mp
      exact syncRead (S := Snapshot) _ (index := 10) (by decide)

def expected : BitVec 32 :=
  BitVec.ofNat 32 ((222#32 ++ 222#32 ++ 222#32 ++ 222#32).cpop.toNat)

theorem expectedCount : expected = 24 := by decide +kernel

theorem wrongResult {images range policy count final}
    (call : CallResult images range policy 0x2000 count
      (sync 0 (Witness.machine code data [] 0x80001bfc) initial) final) :
    final.regs.get? Register.x10 ≠ some expected := by
  obtain ⟨endpoint, trace, atResume, observed⟩ := execution
  have same := trace.returnUnique atResume call.trace call.returnPC
  rw [← same, observed, expectedCount]
  decide

end Riscfree.RV32.Concrete.Wrong
