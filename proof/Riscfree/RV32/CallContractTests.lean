import Riscfree.RV32.CallContract

namespace Riscfree.RV32

private def pool : ConstantData := ⟨0x80001c70, [0, 0, 0, 0]⟩

private def testImage : ExecutableImage :=
  ⟨0x80001bfc, { main := [] }, some pool, [pool.range]⟩

private def testStack : StackRange := StackRange.below 0x5000 64

private def policy : AccessPolicy := callPolicy testImage testStack []

example : policy.read 0x80001c70 4 :=
  ⟨by decide, Or.inr ⟨pool, rfl, by unfold ByteRange.contains; decide⟩⟩

private theorem rejectsRead (address width : Nat) (positive : 0 < width)
    (offStack : ¬ testStack.contains address 1) (offPool : ¬ pool.range.contains address width) :
    ¬ policy.read address width := by
  rintro ⟨_, allowed | ⟨data, member, inside⟩⟩
  · rcases allowed address (Nat.le_refl _) (by omega) with onStack | ⟨region, member, _⟩
    · exact offStack onStack
    · exact List.not_mem_nil member
  · have same : pool = data := by simpa [testImage] using member
    subst data
    exact offPool inside

-- The CANARY address and the bytes after the pool are not authorized reads.
example : ¬ policy.read 0x80001f58 4 :=
  rejectsRead _ _ (by decide) (by unfold testStack StackRange.contains; decide)
    (by unfold ByteRange.contains; decide)

example : ¬ policy.read 0x80001c72 4 :=
  rejectsRead _ _ (by decide) (by unfold testStack StackRange.contains; decide)
    (by unfold ByteRange.contains; decide)

private theorem rejectsWrite (address width : Nat) (offStack : ¬ testStack.contains address width) :
    ¬ policy.write address width := by
  rintro ⟨_, onStack | ⟨region, member, _⟩⟩
  · exact offStack onStack
  · exact List.not_mem_nil member

example : ¬ policy.write 0x80001f58 4 :=
  rejectsWrite _ _ (by unfold testStack StackRange.contains; decide)

example : ¬ policy.write 0x80001c70 4 :=
  rejectsWrite _ _ (by unfold testStack StackRange.contains; decide)

private def canaryRange : ByteRange := ⟨0x80001f58, 4⟩

private def canaryImage : ExecutableImage := { testImage with reserved := [canaryRange] }

-- A small stack whose raw address range contains CANARY is inadmissible.
example (resume : BitVec 32) (machine : Machine) :
    ¬ MachineEntry canaryImage resume 0x80001f60 64 [] machine := by
  intro entry
  have disjoint := entry.stackOwned canaryRange (by simp [canaryImage])
  exact (by unfold ByteRange.disjoint; decide :
    ¬ canaryRange.disjoint ⟨(0x80001f60#32).toNat - 64, 64⟩) disjoint

private def emptyBehavior : Behavior Unit Unit where
  stackBudget := 0
  domain := fun _ => False
  regions := fun _ => []
  bind := fun _ _ _ => True
  post := fun _ _ _ _ => True

example : ¬ VerifiedCall emptyBehavior testImage 0 := by
  rintro ⟨_, _, _, ⟨_, impossible⟩, _⟩
  exact impossible

end Riscfree.RV32
