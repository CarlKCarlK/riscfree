import InstructionTests.ConcretePopcountWitness
import InstructionTests.ConcreteWrongRun

namespace Riscfree.RV32.Concrete.Wrong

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
    · exact packed.left
    · exact packed.right (by decide)
  · simp [image, Program.Disjoint, Program.images]; decide
  · intro text member
    simp only [image, Program.images, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl <;> decide
  · intro reserved member
    simp only [image, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide
  · intro pool member
    simp [image] at member
    subst pool
    apply PopcountWitness.constantReadable (witnessSystem _ _ _) _ _ (by decide)
    intro index value selected
    have inside : index < 16 := by
      by_contra outside
      have absent : (image.constants.getD ⟨0, []⟩).bytes[index]? = none :=
        List.getElem?_eq_none_iff.mpr (by change 16 ≤ index; omega)
      change (image.constants.getD ⟨0, []⟩).bytes[index]? = some value at selected
      rw [absent] at selected
      contradiction
    have read := constantPoolBytes ⟨index, inside⟩
    change (image.constants.getD ⟨0, []⟩).bytes[index]? = some value at selected
    dsimp only at read
    rw [selected] at read
    exact read
  · intro address member
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl

theorem incorrect (stackBytes : Nat) (small : stackBytes ≤ Spec.stackBudget) :
    ¬ CorrectCall Spec image stackBytes := by
  obtain ⟨endpoint, trace, returned, observed⟩ := execution
  apply trace.rejectReturn (admissible.shrink small) returned
  change ¬ endpoint.regs.get? Register.x10 = some expected
  rw [observed, expectedCount]
  decide

theorem noCertificate (stackBytes : Nat) : ¬ VerifiedCall Spec image stackBytes :=
  fun certificate => incorrect stackBytes certificate.budget certificate.correct

end Riscfree.RV32.Concrete.Wrong
