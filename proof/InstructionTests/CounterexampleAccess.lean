import InstructionTests.ConcretePopcountWitness
import Riscfree.RV32.AccessTests

namespace Riscfree.RV32.Concrete.CounterexampleAccess

open LeanRV32D LeanRV32D.Functions RV32IM Routines.Popcount128

-- Address zero is physically readable and writable in the witness, but it
-- lies outside the reviewed stack, caller input, and constant data.
private def data : List (Nat × BitVec 32) :=
  [(0, 0), (0x3000, 0), (0x3004, 0), (0x3008, 0), (0x300c, 0)]

private def image (code : Code) : ExecutableImage :=
  ⟨0x6000, { main := code }, none, []⟩

private def initial : Snapshot := PopcountWitness.snapshot 0x6000

private def frame (code : Code) : Machine := Witness.machine code data [] 0x6000

private theorem loaded (code : Code) (fits : 0x6000 + 4 * code.length ≤ 2 ^ 32) :
    CodeImage code 0x6000 (frame code) :=
  Witness.image code data (fun _ member => nomatch member) fits

private theorem admissible (code : Code) (fits : 0x6000 + 4 * code.length ≤ 2 ^ 32) :
    Admissible Spec (image code) Spec.stackBudget ⟨PopcountWitness.inputPointer, fun _ => 0⟩
      0 0x2000 0x5000 (sync 0 (frame code) initial) := by
  apply PopcountWitness.admissible (image code) code data 0x6000 (fun _ => 0) 64 (by decide) (by decide)
  · intro text member
    simp only [image, Program.images, List.map_nil, List.mem_singleton] at member
    subst text
    exact loaded code fits
  · simp [image, Program.Disjoint, Program.images]
  · intro text member
    simp only [image, Program.images, List.map_nil, List.mem_singleton] at member
    subst text
    exact (by decide : 0x5000 ≤ (0x6000#32).toNat)
  · simp [image]
  · simp [image]
  · intro address member
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl

private theorem fetchFirst (code : Code) (fits : 0x6000 + 4 * code.length ≤ 2 ^ 32)
    (nonempty : 0 < code.length) (uncompressed : isRVC (code[0].1.extractLsb' 0 16) = false) :
    fetch () (sync 0 (frame code) initial) = .ok (.F_Base code[0].1) (sync 0 (frame code) initial) :=
  (witnessSystem code data 0x6000).fetchWord initial code[0].1
    (by decide) (by decide) (by decide) ((loaded code fits).words 0 nonempty) uncompressed

private theorem beforeReturn (code : Code) :
    (sync 0 (frame code) initial).regs.get? Register.PC ≠ some 0x2000 := by
  rw [pcAt initial]
  decide

example : IncorrectCall Spec (image AccessTests.storeGlobal) := by
  have decodes : TableDecodes AccessTests.storeGlobal := by
    intro state privilege landingPad misa misaRead multiply
    decode_table AccessTests.storeGlobal [privilege, landingPad, misaRead, multiply]
  apply (Prefix.done _).rejectVerifiedStore (admissible AccessTests.storeGlobal (by decide))
    (beforeReturn _) (fetchFirst _ (by decide) (by decide) (by decide))
    ((witnessSystem _ _ _).decodeEntry initial decodes (0x0055a023, .STORE (0, reg 5, reg 11, 4))
      (List.mem_cons_self))
    (syncRead initial (index := 11) (by decide))
  rintro ⟨_, stack | ⟨region, member, writable, _⟩⟩
  · exact (by unfold StackRange.contains; decide : ¬ (StackRange.below 0x5000 64).contains 0 4) stack
  · simp only [Spec, callerRegions, List.mem_map] at member
    obtain ⟨_, _, rfl⟩ := member
    cases writable

example : IncorrectCall Spec (image AccessTests.loadGlobal) := by
  have decodes : TableDecodes AccessTests.loadGlobal := by
    intro state privilege landingPad misa misaRead multiply
    decode_table AccessTests.loadGlobal [privilege, landingPad, misaRead, multiply]
  apply (Prefix.done _).rejectVerifiedLoad (admissible AccessTests.loadGlobal (by decide))
    (beforeReturn _) (fetchFirst _ (by decide) (by decide) (by decide))
    ((witnessSystem _ _ _).decodeEntry initial decodes (0x0005a283, .LOAD (0, reg 11, reg 5, false, 4))
      (List.mem_cons_self))
    (syncRead initial (index := 11) (by decide))
  rintro ⟨_, caller | ⟨pool, member, _⟩⟩
  · rcases caller 0 (by decide) (by decide) with stack | ⟨region, member, _, inside⟩
    · exact (by unfold StackRange.contains; decide : ¬ (StackRange.below 0x5000 64).contains 0 1) stack
    · simp only [Spec, callerRegions, List.mem_map] at member
      obtain ⟨address, member, rfl⟩ := member
      simp only [PopcountWitness.inputPointer, inputAddresses, List.mem_cons, List.not_mem_nil,
        or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;>
        exact (by unfold ByteRange.contains; decide : ¬ _) inside
  · simp [image] at member

end Riscfree.RV32.Concrete.CounterexampleAccess
