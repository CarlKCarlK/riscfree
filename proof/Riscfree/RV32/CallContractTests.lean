import Riscfree.RV32.CallContract
import Riscfree.RV32.Model

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

private def pool : ConstantData := ⟨0x80001c70, [0, 0, 0, 0]⟩

private def testImage : ExecutableImage :=
  ⟨0x80001bfc, { main := [] }, some pool, [pool.range], []⟩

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

private def canaryImage : ExecutableImage := { testImage with writableStatic := [canaryRange] }

-- A small stack whose raw address range contains a writable static global (CANARY) is inadmissible.
example (resume : BitVec 32) (machine : Machine) :
    ¬ MachineEntry canaryImage resume 0x80001f60 64 [] machine := by
  intro entry
  have disjoint := entry.stackOwned canaryRange (by simp [canaryImage, ExecutableImage.allLoadRanges])
  exact (by unfold ByteRange.disjoint; decide :
    ¬ canaryRange.disjoint ⟨(0x80001f60#32).toNat - 64, 64⟩) disjoint

-- A nonempty Rust frame may not start at address zero, even if aligned.
example (resume : BitVec 32) (machine : Machine) :
    ¬ MachineEntry testImage resume 16 16 [] machine := by
  intro entry
  have fits : StackFits 16 16 := entry.call.frameFits
  exact (by unfold StackFits; decide : ¬ StackFits 16 16) fits

example : StackFits 0 0 := Or.inl rfl

private def emptyBehavior : Behavior Unit Unit where
  stackBudget := 0
  domain := fun _ => False
  regions := fun _ _ => []
  bind := fun _ _ _ => True
  post := fun _ _ _ _ => True

example : ¬ VerifiedCall emptyBehavior testImage 0 := by
  rintro ⟨_, _, _, ⟨_, impossible⟩, _⟩
  exact impossible

/-! ## Allocation ownership -/

private def ownedStorage : CallerRegion :=
  { range := ⟨0x9000, 64⟩, read := false, write := false, owned := true }

private def ownedPolicy : AccessPolicy := callPolicy testImage testStack [ownedStorage]

-- Ownership alone permits neither a store nor a load.
example : ¬ ownedPolicy.write 0x9000 4 := by
  rintro ⟨_, onStack | ⟨region, member, writable, _⟩⟩
  · exact (by unfold testStack StackRange.contains; decide : ¬ testStack.contains 0x9000 4) onStack
  · simp [ownedStorage] at member
    subst region
    exact absurd writable (by decide)

example : ¬ ownedPolicy.read 0x9000 4 := by
  rintro ⟨_, allowed | ⟨data, member, inside⟩⟩
  · rcases allowed 0x9000 (Nat.le_refl _) (by omega) with onStack | ⟨region, member, readable, _⟩
    · exact (by unfold testStack StackRange.contains; decide : ¬ testStack.contains 0x9000 1) onStack
    · simp [ownedStorage] at member
      subst region
      exact absurd readable (by decide)
  · have same : pool = data := by simpa [testImage] using member
    subst data
    exact (by unfold ByteRange.contains; decide : ¬ pool.range.contains 0x9000 4) inside

-- Owning a protected (read-only / executable) ELF load range is inadmissible even without a write grant.
example (resume : BitVec 32) (machine : Machine) :
    ¬ MachineEntry canaryImage resume 0x5000 64
      [{ range := pool.range, read := false, write := false, owned := true }] machine := by
  intro entry
  have apart := (entry.allocations _ (List.mem_singleton_self _) rfl).1 pool.range (by simp [canaryImage, testImage])
  exact (by unfold ByteRange.disjoint pool ConstantData.range; decide : ¬ pool.range.disjoint pool.range) apart

-- Writing to a protected (read-only / executable) ELF load range is inadmissible even when unowned.
example (resume : BitVec 32) (machine : Machine) :
    ¬ MachineEntry canaryImage resume 0x5000 64
      [{ range := pool.range, read := true, write := true, owned := false }] machine := by
  intro entry
  have apart := (entry.callerOwned _ (List.mem_singleton_self _)).2.2 rfl pool.range (by simp [canaryImage, testImage])
  exact (by unfold ByteRange.disjoint pool ConstantData.range; decide : ¬ pool.range.disjoint pool.range) apart

-- Overlapping owned allocations are inadmissible.
example (resume : BitVec 32) (machine : Machine) :
    ¬ MachineEntry testImage resume 0x5000 64
      [ownedStorage, { ownedStorage with range := ⟨0x9020, 64⟩ }] machine := by
  intro entry
  have separate := entry.allocationsSeparate
  revert separate
  simp [ownedStorage, ByteRange.disjoint]

/-- A PMA map whose boundary falls in the middle of the word at `0x9000`. -/
private def splitRegions : List PMA_Region :=
  [{ wholeSpaceRegion with size := 0x9002 },
   { wholeSpaceRegion with base := 0x9002, size := 0x100000000 - 0x9002 }]

-- Each byte of the word lies in a readable, writable region, but the aligned
-- word access matches no region. Validity must be checked at each width.
example : ∀ offset < 4, (matching_pma splitRegions (.Physaddr (BitVec.ofNat 34 (0x9000 + offset))) 1).isSome := by
  decide +kernel

example : matching_pma splitRegions (.Physaddr (BitVec.ofNat 34 0x9000)) 4 = none := by
  decide +kernel

end Riscfree.RV32
