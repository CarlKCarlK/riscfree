import Riscfree.RV32.OutcomeCall

/-!
# Composing traces for outcome-aware certificates

A routine proof builds each segment of a call over a few images. These
lemmas move such a segment into the full image list of a linked program and
discharge `FinalLinksTerminate` from the segments' instruction addresses.

A segment may use a *prefix* of a listed image: the same base and the first
instructions of its table. A trace over prefixes never retires the omitted
instructions, which is how a proof records that the final link-writing call
of an image is unreachable on its path.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

/-- `small` lists the first instructions of `large` at the same base. -/
def LinkedImage.PrefixOf (small large : LinkedImage) : Prop :=
  small.base = large.base ∧ small.code <+: large.code

theorem LinkedImage.prefixOfSelf (image : LinkedImage) : image.PrefixOf image :=
  ⟨rfl, List.prefix_refl _⟩

private theorem prefixEntry {small large : List (BitVec 32 × instruction)} (isPrefix : small <+: large)
    {index : Nat} (inside : index < small.length) :
    ∃ bound : index < large.length, large[index] = small[index] := by
  obtain ⟨tail, rfl⟩ := isPrefix
  refine ⟨by simp; omega, ?_⟩
  exact List.getElem_append_left inside

namespace LinkedTrace

variable {images : List LinkedImage} {range : StackRange} {policy : AccessPolicy} {stop : BitVec 32}

/-- Move a trace to a larger image list whose images extend the trace's
images, a larger stack range, a larger policy and a new stop address. -/
theorem widen {other : List LinkedImage} {outer : StackRange} {larger : AccessPolicy}
    {newStop : BitVec 32} {count : Nat} {start final : Machine}
    (trace : LinkedTrace images range policy stop count start final)
    (mapped : ∀ image ∈ images, ∃ large ∈ other, image.PrefixOf large)
    (nested : range.subrange outer) (allowed : policy.refines larger)
    (separate : ∀ image ∈ images, ∀ index, image.address index ≠ newStop) :
    LinkedTrace other outer larger newStop count start final := by
  induction trace with
  | done state sp => exact .done state (StackRange.spWithinParent nested sp)
  | next image member index pc _ sp mode fetched decoded retired access _ previous =>
    obtain ⟨large, largeMember, sameBase, isPrefix⟩ := mapped image member
    obtain ⟨bound, entry⟩ := prefixEntry isPrefix index.isLt
    let largeIndex : Fin large.code.length := ⟨index.val, bound⟩
    have address : large.address largeIndex = image.address index := by
      simp only [LinkedImage.address, sameBase, largeIndex]
    have code : large.code[largeIndex.val] = image.code[index.val] := entry
    refine .next large largeMember largeIndex (address ▸ pc)
      (address ▸ separate image member index) (StackRange.spWithinParent nested sp) mode
      (code ▸ fetched) (code ▸ decoded) retired (code ▸ access.weaken allowed) previous

/-- Every state before the end of a trace is at a listed instruction. -/
theorem visits {count : Nat} {start final : Machine}
    (trace : LinkedTrace images range policy stop count start final) :
    ∀ i < count, ∀ state, run i start = some state →
      ∃ image ∈ images, ∃ index : Fin image.code.length,
        state.regs.get? Register.PC = some (image.address index) := by
  induction trace with
  | done => intro i inside; omega
  | next image member index pc _ _ _ _ _ retired _ _ previous =>
    intro i inside state reached
    cases i with
    | zero =>
      simp only [run, Option.some.injEq] at reached
      exact ⟨image, member, index, reached ▸ pc⟩
    | succ i =>
      simp only [run, retired, Option.bind_some] at reached
      exact previous i (by omega) state reached

end LinkedTrace

/-! ## Final link-writing calls -/

/-- The addresses of the final link-writing instructions of the images. -/
def finalLinkAddresses (images : List LinkedImage) : List (BitVec 32) :=
  images.filterMap fun image =>
    match image.code.getLast? with
    | some entry => if writesLink entry.2 then
        some (image.base + BitVec.ofNat 32 ((image.code.length - 1) * 4)) else none
    | none => none

theorem FinalLink.mem {images : List LinkedImage} {pc : BitVec 32} (link : FinalLink images pc) :
    pc ∈ finalLinkAddresses images := by
  obtain ⟨image, member, index, last, address, writes⟩ := link
  refine List.mem_filterMap.mpr ⟨image, member, ?_⟩
  have lastEntry : image.code.getLast? = some image.code[index.val] := by
    rw [List.getLast?_eq_getElem?]
    rw [show image.code.length - 1 = index.val by omega]
    exact List.getElem?_eq_getElem index.isLt
  rw [lastEntry]
  simp only [writes, if_true, Option.some.injEq]
  rw [← address, LinkedImage.address, show image.code.length - 1 = index.val by omega]

/-- No instruction of `images` is at a final link-writing call of `other`. -/
def AvoidsFinalLinks (images other : List LinkedImage) : Prop :=
  ∀ image ∈ images, ∀ index : Fin image.code.length,
    image.address index ∉ finalLinkAddresses other

/-- A nonwrapping image's instruction addresses lie in its byte range. -/
theorem LinkedImage.addressToNat (image : LinkedImage)
    (fits : image.base.toNat + 4 * image.code.length ≤ 2 ^ 32) (index : Fin image.code.length) :
    (image.address index).toNat = image.base.toNat + 4 * index.val := by
  have bound := index.isLt
  unfold LinkedImage.address
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : index.val * 4 < 2 ^ 32)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- A sufficient range condition for `AvoidsFinalLinks`. -/
theorem avoidsFinalLinksOfRanges {images other : List LinkedImage}
    (fits : ∀ image ∈ images, image.base.toNat + 4 * image.code.length ≤ 2 ^ 32)
    (apart : ∀ image ∈ images, ∀ address ∈ finalLinkAddresses other,
      address.toNat < image.base.toNat ∨ image.base.toNat + 4 * image.code.length ≤ address.toNat) :
    AvoidsFinalLinks images other := by
  intro image member index listed
  have position := image.addressToNat (fits image member) index
  have bound := index.isLt
  rcases apart image member _ listed with below | above <;> omega

/-- A returning execution never reaches a final link-writing call. -/
theorem finalLinksReturned {images other : List LinkedImage} {range : StackRange}
    {policy : AccessPolicy} {stop : BitVec 32} {count : Nat} {entry final : Machine}
    (trace : LinkedTrace images range policy stop count entry final)
    (avoids : AvoidsFinalLinks images other) (outcome : CallOutcome) :
    FinalLinksTerminate other outcome count entry := by
  intro i inside state pc reached atPC link
  obtain ⟨image, member, index, address⟩ := trace.visits i inside state reached
  rw [address, Option.some.injEq] at atPC
  exact absurd (atPC ▸ link.mem) (avoids image member index)

/-- An execution that avoids final links until its last step, which ends at a
state other than that instruction's continuation, satisfies the trapped rule. -/
theorem finalLinksTrapped {images other : List LinkedImage} {range : StackRange}
    {policy : AccessPolicy} {stop : BitVec 32} {count : Nat} {entry penultimate final : Machine}
    (trace : LinkedTrace images range policy stop count entry penultimate)
    (avoids : AvoidsFinalLinks images other)
    (whole : run (count + 1) entry = some final)
    (lastPC : ∀ pc, penultimate.regs.get? Register.PC = some pc →
      final.regs.get? Register.PC ≠ some (pc + 4)) :
    FinalLinksTerminate other .trapped (count + 1) entry := by
  intro i inside state pc reached atPC link
  by_cases early : i < count
  · obtain ⟨image, member, index, address⟩ := trace.visits i early state reached
    rw [address, Option.some.injEq] at atPC
    exact absurd (atPC ▸ link.mem) (avoids image member index)
  · have same : i = count := by omega
    subst same
    have penult : state = penultimate := by
      rw [trace.runs, Option.some.injEq] at reached
      exact reached.symm
    subst penult
    refine ⟨rfl, fun j after upto later laterRun => ?_⟩
    have last : j = i + 1 := by omega
    subst last
    rw [whole, Option.some.injEq] at laterRun
    subst laterRun
    exact lastPC pc atPC

/-- A trapped execution that may pass final link-writing calls: no state of
the trace, and not its final state, is at the continuation of any final link. -/
theorem finalLinksAvoidContinuations {images other : List LinkedImage} {range : StackRange}
    {policy : AccessPolicy} {stop target : BitVec 32} {count : Nat} {entry final : Machine}
    (trace : LinkedTrace images range policy stop count entry final)
    (finalPC : final.regs.get? Register.PC = some target)
    (noReturn : ∀ image ∈ images, ∀ index : Fin image.code.length,
      ∀ link ∈ finalLinkAddresses other, image.address index ≠ link + 4)
    (finalAway : ∀ link ∈ finalLinkAddresses other, target ≠ link + 4) :
    FinalLinksTerminate other .trapped count entry := by
  intro i inside state pc reached atPC link
  refine ⟨rfl, fun j after upto later laterRun => ?_⟩
  have listed := link.mem
  by_cases early : j < count
  · obtain ⟨image, member, index, address⟩ := trace.visits j early later laterRun
    rw [address, ne_eq, Option.some.injEq]
    exact noReturn image member index pc listed
  · have last : j = count := by omega
    subst last
    rw [trace.runs, Option.some.injEq] at laterRun
    subst laterRun
    rw [finalPC, ne_eq, Option.some.injEq]
    exact finalAway pc listed

end Riscfree.RV32
