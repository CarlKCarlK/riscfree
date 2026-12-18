import Riscfree.RV32.Compose.Machine

/-!
# Shared allocation, stack, return-site and caller-region resources

Data-structure-independent resource abstractions matching `CallContract.lean`
without narrowing the shared call contract:

* `ByteRange.subrange` and disjointness/covering transport lemmas.
* `AllocSlot`: one owned mutable allocation (`fits`, outside protected ranges,
  `Accessible`).
* `StackSlot`: a 16-byte-aligned stack region outside all ELF load ranges.
* `ReturnSite`: an aligned return address outside the callee's program text.
* `RegionLayout`: lossless decomposition of any `List CallerRegion` into
  `owned`, `extraWritable`, and `extraReadOnly` ranges. Non-owned read-only
  regions are NOT forced to lie outside `image.reserved` or inside owned
  allocations, preserving full fidelity to `MachineEntry`.
* `OwnedLayout`: documented specialization for contracts whose every caller
  region lies inside an owned allocation.
* `callUnchanged` and `callUnchanged_writable`: generic memory frame lemmas
  over any `RegionLayout` and `Invocation.Certified`.
-/

namespace Riscfree.RV32.Compose

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

/-! ## ByteRange geometry and covering transport -/

/-- `inner` lies completely within `outer`. -/
def ByteRange.subrange (inner outer : ByteRange) : Prop :=
  outer.start ≤ inner.start ∧ inner.start + inner.size ≤ outer.start + outer.size

theorem ByteRange.subrange_refl (range : ByteRange) : ByteRange.subrange range range :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem ByteRange.disjoint_symm {first second : ByteRange} (apart : first.disjoint second) :
    second.disjoint first := by
  rcases apart with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem ByteRange.disjoint_leftSubrange {inner outer other : ByteRange}
    (apart : outer.disjoint other) (sub : ByteRange.subrange inner outer) :
    inner.disjoint other :=
  ByteRange.disjoint_symm
    (ByteRange.disjointRightSubrange (ByteRange.disjoint_symm apart) sub.1 sub.2)

theorem ByteRange.disjoint_rightSubrange {other inner outer : ByteRange}
    (apart : other.disjoint outer) (sub : ByteRange.subrange inner outer) :
    other.disjoint inner :=
  ByteRange.disjointRightSubrange apart sub.1 sub.2

theorem ByteRange.contains_of_subrange {inner outer : ByteRange}
    (sub : ByteRange.subrange inner outer) {address width : Nat}
    (inside : inner.contains address width) : outer.contains address width :=
  ⟨inside.1, Nat.le_trans sub.1 inside.2.1, Nat.le_trans inside.2.2 sub.2⟩

theorem ByteRange.accessible_of_subrange {inner outer : ByteRange} {machine : Machine}
    (accessible : outer.Accessible machine) (sub : ByteRange.subrange inner outer) :
    inner.Accessible machine :=
  fun address width widths aligned inside =>
    accessible address width widths aligned (ByteRange.contains_of_subrange sub inside)

/-- If every byte of `sub` is covered by `sup` and `range` is disjoint from
every entry of `sup`, then `range` is disjoint from every entry of `sub`. -/
theorem ByteRange.disjoint_of_covered {sub sup : List ByteRange} {range : ByteRange}
    (covered : RangesCovered sub sup) (apart : ∀ s ∈ sup, s.disjoint range) :
    ∀ r ∈ sub, r.disjoint range := by
  intro r member
  by_cases hR : r.size = 0
  · exact Or.inl hR
  by_cases hRange : range.size = 0
  · exact Or.inr (Or.inl hRange)
  by_cases hBefore : r.start + r.size ≤ range.start
  · exact Or.inr (Or.inr (Or.inl hBefore))
  by_cases hAfter : range.start + range.size ≤ r.start
  · exact Or.inr (Or.inr (Or.inr hAfter))
  -- Otherwise `max r.start range.start` lies in both `r` and `range`, contradicting `apart`.
  exfalso
  let overlap := max r.start range.start
  have inR : r.contains overlap 1 := by
    simp only [ByteRange.contains, overlap]; omega
  obtain ⟨s, sMem, inS⟩ := covered overlap ⟨r, member, inR⟩
  have sApart := apart s sMem
  simp only [ByteRange.disjoint, ByteRange.contains, overlap] at sApart inS
  omega

/-! ## Reusable resource slots -/

/-- One exclusively owned, mutable allocation outside `guarded` load ranges. -/
structure AllocSlot (guarded : List ByteRange) (range : ByteRange) (machine : Machine) : Prop where
  fits : range.start + range.size ≤ 2 ^ 32
  outsideProtected : ∀ r ∈ guarded, r.disjoint range
  accessible : range.Accessible machine

theorem AllocSlot.ofPma {guarded : List ByteRange} {range : ByteRange} {first second : Machine}
    (slot : AllocSlot guarded range first) (same : SamePma first second) :
    AllocSlot guarded range second :=
  { slot with accessible := accessible_ofPma slot.accessible same }

theorem AllocSlot.ofCovered {sub sup : List ByteRange} {range : ByteRange} {machine : Machine}
    (slot : AllocSlot sup range machine) (covered : RangesCovered sub sup) :
    AllocSlot sub range machine :=
  { slot with outsideProtected := ByteRange.disjoint_of_covered covered slot.outsideProtected }

theorem AllocSlot.subrange {guarded : List ByteRange} {inner outer : ByteRange} {machine : Machine}
    (slot : AllocSlot guarded outer machine) (sub : ByteRange.subrange inner outer) :
    AllocSlot guarded inner machine where
  fits := Nat.le_trans sub.2 slot.fits
  outsideProtected := fun r member => ByteRange.disjoint_rightSubrange (slot.outsideProtected r member) sub
  accessible := ByteRange.accessible_of_subrange slot.accessible sub

/-- A 16-byte-aligned stack of `stackBytes` bytes below `sp`, accessible and
disjoint from every ELF load range in `allLoads`. -/
structure StackSlot (allLoads : List ByteRange) (sp : BitVec 32) (stackBytes : Nat)
    (machine : Machine) : Prop where
  aligned : sp.toNat % 16 = 0
  frameFits : StackFits stackBytes sp.toNat
  accessible : StackAccessible (StackRange.below sp stackBytes) machine
  outsideLoads : ∀ load ∈ allLoads, load.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩

theorem StackSlot.fits {allLoads : List ByteRange} {sp : BitVec 32} {bytes : Nat}
    {machine : Machine} (slot : StackSlot allLoads sp bytes machine) : bytes ≤ sp.toNat :=
  slot.frameFits.le

/-- The `ByteRange` occupied by `stackBytes` bytes below `sp`. -/
def StackSlot.byteRange (sp : BitVec 32) (stackBytes : Nat) : ByteRange :=
  ⟨sp.toNat - stackBytes, stackBytes⟩

theorem StackSlot.ofPma {allLoads : List ByteRange} {sp : BitVec 32} {stackBytes : Nat}
    {first second : Machine} (slot : StackSlot allLoads sp stackBytes first)
    (same : SamePma first second) : StackSlot allLoads sp stackBytes second :=
  { slot with accessible := stackAccessible_ofPma slot.accessible same }

theorem StackSlot.shrink {allLoads : List ByteRange} {sp : BitVec 32} {small large : Nat}
    {machine : Machine} (slot : StackSlot allLoads sp large machine) (le : small ≤ large) :
    StackSlot allLoads sp small machine where
  aligned := slot.aligned
  frameFits := slot.frameFits.shrink le
  accessible := fun address width widths aligned inside =>
    slot.accessible address width widths aligned (StackRange.belowContains le inside)
  outsideLoads := fun load member =>
    ByteRange.disjointBelow le slot.fits (slot.outsideLoads load member)

theorem StackSlot.ofCovered {sub sup : List ByteRange} {sp : BitVec 32} {stackBytes : Nat}
    {machine : Machine} (slot : StackSlot sup sp stackBytes machine)
    (covered : RangesCovered sub sup) : StackSlot sub sp stackBytes machine :=
  { slot with outsideLoads := ByteRange.disjoint_of_covered covered slot.outsideLoads }

theorem StackSlot.ofEntry {image : ExecutableImage} {resume sp : BitVec 32} {stackBytes : Nat}
    {regions : List CallerRegion} {machine : Machine}
    (entry : MachineEntry image resume sp stackBytes regions machine) :
    StackSlot image.allLoadRanges sp stackBytes machine where
  aligned := entry.call.stackAligned
  frameFits := entry.call.frameFits
  accessible := entry.call.stackAccessible
  outsideLoads := entry.stackOwned

/-- A valid 4-byte-aligned return address outside the callee's program text. -/
structure ReturnSite (image : ExecutableImage) (resume : BitVec 32) : Prop where
  aligned : resume.toNat % 4 = 0
  outsideText : ¬ image.program.text image.entry resume.toNat

theorem ReturnSite.ofEntry {image : ExecutableImage} {resume sp : BitVec 32} {stackBytes : Nat}
    {regions : List CallerRegion} {machine : Machine}
    (entry : MachineEntry image resume sp stackBytes regions machine) :
    ReturnSite image resume where
  aligned := by
    have b0 : resume[0] = false := by
      have eq := entry.call.mode.returnLow
      have := congrArg (fun x : BitVec 32 => x[0]) eq
      simpa using this.symm
    have b1 : resume[1] = false := entry.call.mode.returnNext
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq] at b0 b1
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one, decide_eq_false_iff_not] at b0 b1
    omega
  outsideText := entry.call.resumeOutside

theorem ReturnSite.returnLow {image : ExecutableImage} {resume : BitVec 32}
    (site : ReturnSite image resume) : 0xfffffffe#32 &&& resume = resume :=
  maskEven resume (alignedBits resume site.aligned).1

theorem ReturnSite.returnNext {image : ExecutableImage} {resume : BitVec 32}
    (site : ReturnSite image resume) : resume[1] = false :=
  (alignedBits resume site.aligned).2

/-! ## Lossless CallerRegion layout -/

/-- Exact, lossless decomposition of a call's `CallerRegion` list into:
* `owned`: the owned allocations (in order, matching `regions.filter (·.owned)`),
* `extraWritable`: non-owned writable regions (must fit, stay apart from stack
  and `image.reserved`; need not be `Accessible` or disjoint from other regions),
* `extraReadOnly`: non-owned read-only regions (must fit and stay apart from
  stack; MAY overlap `image.reserved`, e.g., read-only slices into `.rodata`,
  and need not be `Accessible` or disjoint from other regions).

Every `CallerRegion` list admits a canonical `RegionLayout`, so this abstraction
never narrows the shared `MachineEntry` contract. -/
structure RegionLayout (regions : List CallerRegion)
    (owned extraWritable extraReadOnly : List ByteRange) : Prop where
  ownedMatch : (regions.filter (·.owned)).map (·.range) = owned
  covered : ∀ region ∈ regions,
    (∃ area ∈ owned, ByteRange.subrange region.range area) ∨
    (∃ area ∈ extraWritable, ByteRange.subrange region.range area) ∨
    (region.write = false ∧ ∃ area ∈ extraReadOnly, ByteRange.subrange region.range area)

/-- Specialized layout for contracts whose every caller region lies inside an
owned allocation (`extraWritable = []`, `extraReadOnly = []`).

Note: this is strictly stronger than `MachineEntry`, which also permits
non-owned read-only or writable regions outside owned allocations. Use
`RegionLayout` directly whenever a contract has non-owned regions outside its
owned allocations. -/
abbrev OwnedLayout (regions : List CallerRegion) (owned : List ByteRange) : Prop :=
  RegionLayout regions owned [] []

theorem OwnedLayout.mk {regions : List CallerRegion} {owned : List ByteRange}
    (ownedMatch : (regions.filter (·.owned)).map (·.range) = owned)
    (inside : ∀ region ∈ regions, ∃ area ∈ owned, ByteRange.subrange region.range area) :
    OwnedLayout regions owned :=
  ⟨ownedMatch, fun region member => Or.inl (inside region member)⟩

/-! ## Extracting and constructing MachineEntry facts -/

/-- Build a `MachineEntry` from `CallEntry`, `RegionLayout`, and resource facts
without narrowing the shared contract for read-only or non-owned regions. -/
theorem machineEntryOf {image : ExecutableImage} {resume sp : BitVec 32} {stackBytes : Nat}
    {regions : List CallerRegion} {owned extraWritable extraReadOnly : List ByteRange}
    {machine : Machine}
    (layout : RegionLayout regions owned extraWritable extraReadOnly)
    (call : CallEntry image.program image.entry resume sp stackBytes machine)
    (multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1)
    (constants : ∀ data ∈ image.constants, data.Loaded machine)
    (stackOwned : ∀ load ∈ image.allLoadRanges, load.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩)
    (ownedSlots : ∀ area ∈ owned, AllocSlot image.reserved area machine ∧
      area.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩)
    (ownedSeparate : owned.Pairwise ByteRange.disjoint)
    (extraWritableOk : ∀ area ∈ extraWritable,
      area.start + area.size ≤ 2 ^ 32 ∧
      area.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩ ∧
      ∀ reserved ∈ image.reserved, reserved.disjoint area)
    (extraReadOnlyOk : ∀ area ∈ extraReadOnly,
      area.start + area.size ≤ 2 ^ 32 ∧
      area.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩) :
    MachineEntry image resume sp stackBytes regions machine where
  call := call
  multiply := multiply
  constantsLoaded := constants
  stackOwned := stackOwned
  callerOwned := by
    intro region member
    rcases layout.covered region member with
      ⟨area, areaMem, sub⟩ | ⟨area, areaMem, sub⟩ | ⟨ro, area, areaMem, sub⟩
    · obtain ⟨slot, apartStack⟩ := ownedSlots area areaMem
      refine ⟨Nat.le_trans sub.2 slot.fits,
        ByteRange.disjoint_leftSubrange apartStack sub,
        fun _ reserved rMem => ByteRange.disjoint_rightSubrange (slot.outsideProtected reserved rMem) sub⟩
    · obtain ⟨fits, apartStack, outsideRes⟩ := extraWritableOk area areaMem
      refine ⟨Nat.le_trans sub.2 fits,
        ByteRange.disjoint_leftSubrange apartStack sub,
        fun _ reserved rMem => ByteRange.disjoint_rightSubrange (outsideRes reserved rMem) sub⟩
    · obtain ⟨fits, apartStack⟩ := extraReadOnlyOk area areaMem
      refine ⟨Nat.le_trans sub.2 fits,
        ByteRange.disjoint_leftSubrange apartStack sub,
        fun writable => absurd (ro.symm.trans writable) (by decide)⟩
  allocations := by
    intro region member isOwned
    have areaMem : region.range ∈ owned := by
      rw [← layout.ownedMatch]
      exact List.mem_map.mpr ⟨region, List.mem_filter.mpr ⟨member, isOwned⟩, rfl⟩
    have slot := (ownedSlots _ areaMem).1
    exact ⟨slot.outsideProtected, slot.accessible⟩
  allocationsSeparate := by
    rw [layout.ownedMatch]
    exact ownedSeparate

/-- Extract `AllocSlot`s, stack disjointness, and pairwise separation for the
owned allocations of any `MachineEntry`. -/
theorem ownedSlotsOfEntry {image : ExecutableImage} {resume sp : BitVec 32} {stackBytes : Nat}
    {regions : List CallerRegion} {owned extraWritable extraReadOnly : List ByteRange}
    {machine : Machine}
    (layout : RegionLayout regions owned extraWritable extraReadOnly)
    (entry : MachineEntry image resume sp stackBytes regions machine) :
    (∀ area ∈ owned, AllocSlot image.reserved area machine ∧
      area.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩) ∧
    owned.Pairwise ByteRange.disjoint := by
  refine ⟨fun area member => ?_, layout.ownedMatch ▸ entry.allocationsSeparate⟩
  rw [← layout.ownedMatch] at member
  obtain ⟨region, filtered, rfl⟩ := List.mem_map.mp member
  obtain ⟨regionMem, isOwned⟩ := List.mem_filter.mp filtered
  have ownedFact := entry.callerOwned region regionMem
  have allocFact := entry.allocations region regionMem isOwned
  exact ⟨⟨ownedFact.1, allocFact.1, allocFact.2⟩, ownedFact.2.1⟩

/-! ## Generic call memory frame lemmas -/

/-- A certified call writes no byte outside its stack and its writable regions
(`region.write = true`). This applies directly to any contract, including
contracts with read-only owned or non-owned regions. -/
theorem callUnchanged_writable {call : Invocation} {image : ExecutableImage}
    {stackBytes count : Nat} {resume sp : BitVec 32} {entry returned : Machine}
    (certified : call.Certified image stackBytes resume sp count entry returned) {byte : Nat}
    (notStack : ¬ (StackRange.below sp stackBytes).contains byte 1)
    (notWritable : ∀ region ∈ call.behavior.regions call.args call.input,
      region.write = true → ¬ region.range.contains byte 1) :
    returned.mem[byte]? = entry.mem[byte]? := by
  apply certified.result.memory byte
  intro address width allowed low high
  obtain ⟨_, written⟩ := allowed
  rcases written with stack | ⟨region, member, writable, contained⟩
  · apply notStack
    simp only [StackRange.contains] at stack ⊢
    omega
  · apply notWritable region member writable
    simp only [ByteRange.contains] at contained ⊢
    omega

/-- A call with no stack and no writable caller regions preserves the byte map. -/
theorem callMemory_of_readOnly {call : Invocation} {image : ExecutableImage}
    {stackBytes count : Nat} {resume sp : BitVec 32} {entry returned : Machine}
    (certified : call.Certified image stackBytes resume sp count entry returned)
    (stackZero : stackBytes = 0)
    (readOnly : ∀ region ∈ call.behavior.regions call.args call.input, region.write = false) :
    returned.mem = entry.mem := by
  apply Std.ExtHashMap.ext_getElem?
  intro byte
  apply callUnchanged_writable certified
  · simp only [StackRange.below, StackRange.contains, stackZero, Nat.sub_zero]
    omega
  · intro region member write
    rw [readOnly region member] at write
    cases write

/-- Under a `RegionLayout`, a certified call writes no byte outside its stack,
`owned` allocations, and `extraWritable` regions (`extraReadOnly` is never
written). Note: this treats read-only owned regions as potentially written;
prefer `callUnchanged_writable` or `callPreserved_writable` whenever a contract
has read-only owned regions. -/
theorem callUnchanged {call : Invocation} {image : ExecutableImage} {stackBytes count : Nat}
    {resume sp : BitVec 32} {entry returned : Machine}
    {owned extraWritable extraReadOnly : List ByteRange}
    (layout : RegionLayout (call.behavior.regions call.args call.input) owned extraWritable extraReadOnly)
    (certified : call.Certified image stackBytes resume sp count entry returned) {byte : Nat}
    (notStack : ¬ (StackRange.below sp stackBytes).contains byte 1)
    (notOwned : ∀ area ∈ owned, ¬ area.contains byte 1)
    (notWritable : ∀ area ∈ extraWritable, ¬ area.contains byte 1) :
    returned.mem[byte]? = entry.mem[byte]? := by
  apply callUnchanged_writable certified notStack
  intro region member writable inRegion
  rcases layout.covered region member with
    ⟨area, areaMem, sub⟩ | ⟨area, areaMem, sub⟩ | ⟨ro, _⟩
  · exact notOwned area areaMem (ByteRange.contains_of_subrange sub inRegion)
  · exact notWritable area areaMem (ByteRange.contains_of_subrange sub inRegion)
  · exact absurd (ro.symm.trans writable) (by decide)

/-- A certified call preserves every byte of `range` whenever `range` is
disjoint from the stack and from every writable caller region (`write = true`).
In particular, read-only owned regions are automatically preserved. -/
theorem callPreserved_writable {call : Invocation} {image : ExecutableImage}
    {stackBytes count : Nat} {resume sp : BitVec 32} {entry returned : Machine}
    {range : ByteRange}
    (certified : call.Certified image stackBytes resume sp count entry returned)
    (apartStack : range.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩)
    (apartWritable : ∀ region ∈ call.behavior.regions call.args call.input,
      region.write = true → range.disjoint region.range) :
    ∀ byte, range.start ≤ byte → byte < range.start + range.size →
      returned.mem[byte]? = entry.mem[byte]? := by
  intro byte low high
  apply callUnchanged_writable certified
  · intro inStack
    have fits := certified.admissible.2.2.call.stackFits
    simp only [ByteRange.disjoint, StackRange.below, StackRange.contains] at apartStack inStack
    omega
  · intro region member writable inRegion
    have d := apartWritable region member writable
    simp only [ByteRange.disjoint, ByteRange.contains] at d inRegion
    omega

end Riscfree.RV32.Compose
