import InstructionTests.ConcretePopcountWitness
import InstructionTests.ConcreteRecursiveRun

namespace Riscfree.RV32.Concrete.Recursive

open LeanRV32D LeanRV32D.Functions RV32IM Routines.Popcount128

theorem admissible :
    Admissible Spec image Spec.stackBudget ⟨PopcountWitness.inputPointer, fun _ => 222⟩
      (222#32 ++ 222#32 ++ 222#32 ++ 222#32) 0x2000 0x5000
      (sync 0 (Witness.machine code data [] 0x80001bfc) initial) := by
  have valid : Witness.Valid [] := by intro entry member; cases member
  have packed : CodeImage (firstText ++ secondText) 0x80001bfc
      (Witness.machine code data [] 0x80001bfc) :=
    Witness.image code data valid (by decide)
  apply PopcountWitness.admissible image code data 0x80001bfc (fun _ => 222) 64 (by decide) (by decide)
  · intro text member
    simp only [image, Program.images, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl
    · exact packed.right (by decide)
    · exact packed.left
  · simp [image, Program.Disjoint, Program.images]; decide
  · intro text member
    simp only [image, Program.images, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl <;> decide
  · intro reserved member
    simp only [image, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide
  · simp [image]
  · intro address member
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl

theorem noCertificate : IncorrectCall Spec image := by
  obtain ⟨endpoint, trace, observed⟩ := execution
  apply trace.rejectVerifiedStack admissible
  rintro ⟨sp, read, low, _⟩
  have same := Option.some.inj (read.symm.trans observed)
  subst sp
  exact (by decide : ¬ (StackRange.below 0x5000 Spec.stackBudget).low ≤ (0x4fb0#32).toNat) low

end Riscfree.RV32.Concrete.Recursive
