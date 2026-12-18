import Riscfree.RV32.CallContract
import Routines.Popcount128.Spec

/-!
# Existing contracts keep their meaning under allocation ownership

`Legacy` is a frozen copy of the shared call contract before `CallerRegion`
gained `owned` and `MachineEntry` gained its allocation clauses (source
`0579c38`, `proof/Riscfree/RV32/CallContract.lean`). It is test-only and in
no approval closure.

A legacy behavior lifts to the current contract with every region unowned.
The theorems below prove that the lifted behavior has exactly the same
admissible calls, correctness, input coverage, certificates, and refutations.
The current contract is equivalent on such behaviors, not merely stronger, so
an existing statement neither weakens its guarantee nor gains obligations.
`Popcount128` instantiates this for the default starter's approved statement:
its migrated text is the lift of a frozen copy of the approved text.
-/

namespace Riscfree.RV32.Legacy

open LeanRV32D LeanRV32D.Functions RV32IM

structure CallerRegion where
  range : ByteRange
  read : Bool
  write : Bool

structure Behavior (Arguments Input : Type) where
  stackBudget : Nat
  domain : Input → Prop
  regions : Arguments → Input → List CallerRegion
  bind : Machine → Arguments → Input → Prop
  post : Arguments → Input → Machine → Machine → Prop

def callPolicy (image : ExecutableImage) (stack : StackRange)
    (regions : List CallerRegion) : AccessPolicy :=
  ⟨fun address width => width ∈ [1, 2, 4] ∧
    ((∀ byte, address ≤ byte → byte < address + width →
        stack.contains byte 1 ∨ ∃ region ∈ regions, region.read = true ∧ region.range.contains byte 1) ∨
      ∃ data ∈ image.constants, data.range.contains address width),
    fun address width => width ∈ [1, 2, 4] ∧
      (stack.contains address width ∨
        ∃ region ∈ regions, region.write = true ∧ region.range.contains address width)⟩

structure MachineEntry (image : ExecutableImage) (resume sp : BitVec 32) (stackBytes : Nat)
    (regions : List CallerRegion) (machine : Machine) : Prop where
  call : CallEntry image.program image.entry resume sp stackBytes machine
  multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1
  constantsLoaded : ∀ data ∈ image.constants, data.Loaded machine
  stackOwned : ∀ reserved ∈ image.reserved, reserved.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩
  callerOwned : ∀ region ∈ regions, region.range.start + region.range.size ≤ 2 ^ 32 ∧
    region.range.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩ ∧
    (region.write = true → ∀ reserved ∈ image.reserved, reserved.disjoint region.range)

def Admissible {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) (args : Arguments) (input : Input)
    (resume sp : BitVec 32) (machine : Machine) : Prop :=
  behavior.domain input ∧ behavior.bind machine args input ∧
    MachineEntry image resume sp stackBytes (behavior.regions args input) machine

def CorrectCall {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) : Prop :=
  ∀ args input resume sp machine, Admissible behavior image stackBytes args input resume sp machine →
    ∃ count final,
      CallResult (image.program.images image.entry) (StackRange.below sp stackBytes)
        (callPolicy image (StackRange.below sp stackBytes) (behavior.regions args input))
        resume count machine final ∧ behavior.post args input machine final

def CoversDomain {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) : Prop :=
  ∀ input, behavior.domain input →
    ∃ args resume sp machine, Admissible behavior image stackBytes args input resume sp machine

structure VerifiedCall {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) : Prop where
  budget : stackBytes ≤ behavior.stackBudget
  boundedBudget : behavior.stackBudget ≤ maxStackBudget
  correct : CorrectCall behavior image stackBytes
  inhabited : ∃ input, behavior.domain input
  coverage : CoversDomain behavior image stackBytes

def IncorrectCall {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) : Prop :=
  ∀ stackBytes, ¬ VerifiedCall behavior image stackBytes

/-! ## Lifting to the current contract -/

def CallerRegion.lift (region : CallerRegion) : Riscfree.RV32.CallerRegion :=
  { range := region.range, read := region.read, write := region.write }

def Behavior.lift {Arguments Input : Type} (behavior : Behavior Arguments Input) :
    Riscfree.RV32.Behavior Arguments Input :=
  { stackBudget := behavior.stackBudget, domain := behavior.domain,
    regions := fun args input => (behavior.regions args input).map CallerRegion.lift,
    bind := behavior.bind, post := behavior.post }

variable {Arguments Input : Type} {image : ExecutableImage}

theorem callPolicy_lift (stack : StackRange) (regions : List CallerRegion) :
    Riscfree.RV32.callPolicy image stack (regions.map CallerRegion.lift) =
      callPolicy image stack regions := by
  simp [Riscfree.RV32.callPolicy, callPolicy, CallerRegion.lift]

theorem machineEntry_lift (noStatic : image.writableStatic = [])
    {resume sp : BitVec 32} {stackBytes : Nat}
    {regions : List CallerRegion} {machine : Machine} :
    Riscfree.RV32.MachineEntry image resume sp stackBytes (regions.map CallerRegion.lift) machine ↔
      MachineEntry image resume sp stackBytes regions machine := by
  have allEq : image.allLoadRanges = image.reserved := by
    simp [ExecutableImage.allLoadRanges, noStatic]
  constructor
  · intro entry
    exact ⟨entry.call, entry.multiply, entry.constantsLoaded, by simpa [allEq] using entry.stackOwned,
      fun region member => entry.callerOwned region.lift (List.mem_map_of_mem member)⟩
  · intro entry
    have unowned : ∀ region ∈ regions.map CallerRegion.lift, region.owned = false := by
      simp [CallerRegion.lift]
    have allocations :=
      Riscfree.RV32.MachineEntry.allocations_of_unowned (image := image) (machine := machine) unowned
    refine ⟨entry.call, entry.multiply, entry.constantsLoaded, by simpa [allEq] using entry.stackOwned, ?_,
      allocations.1, allocations.2⟩
    intro region member
    obtain ⟨original, listed, rfl⟩ := List.mem_map.mp member
    exact entry.callerOwned original listed

theorem admissible_lift (noStatic : image.writableStatic = [])
    {behavior : Behavior Arguments Input} {stackBytes : Nat}
    {args : Arguments} {input : Input} {resume sp : BitVec 32} {machine : Machine} :
    Riscfree.RV32.Admissible behavior.lift image stackBytes args input resume sp machine ↔
      Admissible behavior image stackBytes args input resume sp machine :=
  and_congr Iff.rfl (and_congr Iff.rfl (machineEntry_lift noStatic))

theorem correctCall_lift (noStatic : image.writableStatic = [])
    {behavior : Behavior Arguments Input} {stackBytes : Nat} :
    Riscfree.RV32.CorrectCall behavior.lift image stackBytes ↔
      CorrectCall behavior image stackBytes := by
  constructor
  · intro correct args input resume sp machine admissible
    obtain ⟨count, final, result, post⟩ :=
      correct args input resume sp machine ((admissible_lift noStatic).mpr admissible)
    refine ⟨count, final, ?_, post⟩
    rw [← callPolicy_lift]
    exact result
  · intro correct args input resume sp machine admissible
    obtain ⟨count, final, result, post⟩ :=
      correct args input resume sp machine ((admissible_lift noStatic).mp admissible)
    refine ⟨count, final, ?_, post⟩
    change CallResult _ _ (Riscfree.RV32.callPolicy image _ ((behavior.regions args input).map CallerRegion.lift))
      _ _ _ _
    rw [callPolicy_lift]
    exact result

theorem coversDomain_lift (noStatic : image.writableStatic = [])
    {behavior : Behavior Arguments Input} {stackBytes : Nat} :
    Riscfree.RV32.CoversDomain behavior.lift image stackBytes ↔
      CoversDomain behavior image stackBytes := by
  constructor
  · intro covers input domain
    obtain ⟨args, resume, sp, machine, admissible⟩ := covers input domain
    exact ⟨args, resume, sp, machine, (admissible_lift noStatic).mp admissible⟩
  · intro covers input domain
    obtain ⟨args, resume, sp, machine, admissible⟩ := covers input domain
    exact ⟨args, resume, sp, machine, (admissible_lift noStatic).mpr admissible⟩

theorem verifiedCall_lift (noStatic : image.writableStatic = [])
    {behavior : Behavior Arguments Input} {stackBytes : Nat} :
    Riscfree.RV32.VerifiedCall behavior.lift image stackBytes ↔
      VerifiedCall behavior image stackBytes := by
  constructor
  · intro verified
    exact ⟨verified.budget, verified.boundedBudget, (correctCall_lift noStatic).mp verified.correct,
      verified.inhabited, (coversDomain_lift noStatic).mp verified.coverage⟩
  · intro verified
    exact ⟨verified.budget, verified.boundedBudget, (correctCall_lift noStatic).mpr verified.correct,
      verified.inhabited, (coversDomain_lift noStatic).mpr verified.coverage⟩

theorem incorrectCall_lift (noStatic : image.writableStatic = [])
    {behavior : Behavior Arguments Input} :
    Riscfree.RV32.IncorrectCall behavior.lift image ↔ IncorrectCall behavior image :=
  forall_congr' fun _ => not_congr (verifiedCall_lift noStatic)

/-! ## Every unowned behavior is a lifted legacy behavior

A current behavior none of whose regions is owned, for any arguments, is
exactly the lift of the legacy behavior obtained by dropping `owned`. Its
certificates and refutations therefore mean what they meant before the
contract change. This covers every statement migrated by adding `, false` to
its anonymous `CallerRegion` literals, such as the archived BoundedVec
fixture's statements. -/

def CallerRegion.lower (region : Riscfree.RV32.CallerRegion) : CallerRegion :=
  ⟨region.range, region.read, region.write⟩

def Behavior.lower (behavior : Riscfree.RV32.Behavior Arguments Input) : Behavior Arguments Input :=
  { stackBudget := behavior.stackBudget, domain := behavior.domain,
    regions := fun args input => (behavior.regions args input).map CallerRegion.lower,
    bind := behavior.bind, post := behavior.post }

theorem lift_lower {behavior : Riscfree.RV32.Behavior Arguments Input}
    (unowned : ∀ args input, ∀ region ∈ behavior.regions args input, region.owned = false) :
    (Behavior.lower behavior).lift = behavior := by
  cases behavior with
  | mk stackBudget domain regions bind post =>
    simp only [Behavior.lift, Behavior.lower, List.map_map]
    congr
    funext args input
    conv_rhs => rw [← List.map_id (regions args input)]
    apply List.map_congr_left
    intro region member
    have owned := unowned args input region member
    cases region
    simp_all [CallerRegion.lift, CallerRegion.lower]

theorem verifiedCall_of_unowned (noStatic : image.writableStatic = [])
    {behavior : Riscfree.RV32.Behavior Arguments Input} {stackBytes : Nat}
    (unowned : ∀ args input, ∀ region ∈ behavior.regions args input, region.owned = false) :
    Riscfree.RV32.VerifiedCall behavior image stackBytes ↔
      VerifiedCall (Behavior.lower behavior) image stackBytes := by
  conv_lhs => rw [← lift_lower unowned]
  exact verifiedCall_lift noStatic

theorem incorrectCall_of_unowned (noStatic : image.writableStatic = [])
    {behavior : Riscfree.RV32.Behavior Arguments Input}
    (unowned : ∀ args input, ∀ region ∈ behavior.regions args input, region.owned = false) :
    Riscfree.RV32.IncorrectCall behavior image ↔ IncorrectCall (Behavior.lower behavior) image := by
  conv_lhs => rw [← lift_lower unowned]
  exact incorrectCall_lift noStatic

/-! ## The default starter's approved `popcount128` statement

A frozen copy of the region list and statement as approved before the
migration. Everything else in the statement is shared, unchanged text. -/

namespace Popcount128

open Routines.Popcount128 (inputAddresses inputBits InputWords stackBudget)

def callerRegions (args : Routines.Popcount128.Arguments) : List CallerRegion :=
  (inputAddresses args.pointer).map fun address => ⟨⟨address.toNat, 4⟩, true, false⟩

def Spec : Behavior Routines.Popcount128.Arguments (BitVec 128) where
  stackBudget := stackBudget
  domain := fun _ => True
  regions args _ := callerRegions args
  bind := fun machine args bits =>
    machine.regs.get? Register.x10 = some args.pointer ∧
    InputWords machine args.pointer args.words ∧
    args.pointer ≠ 0 ∧ args.pointer.toNat + 16 < 2 ^ 32 ∧
    inputBits args.words args.pointer = bits
  post := fun _ bits _ final =>
    final.regs.get? Register.x10 = some (BitVec.ofNat 32 bits.cpop.toNat)

/-- The migrated statement is the lift of the approved one. -/
theorem migrated : Routines.Popcount128.Spec = Spec.lift := by
  simp only [Routines.Popcount128.Spec, Spec, Behavior.lift,
    callerRegions, List.map_map]
  rfl

theorem verifiedCall_migrated (noStatic : image.writableStatic = []) {stackBytes : Nat} :
    Riscfree.RV32.VerifiedCall Routines.Popcount128.Spec image stackBytes ↔
      VerifiedCall Spec image stackBytes := by
  rw [migrated]
  exact verifiedCall_lift noStatic

theorem incorrectCall_migrated (noStatic : image.writableStatic = []) :
    Riscfree.RV32.IncorrectCall Routines.Popcount128.Spec image ↔ IncorrectCall Spec image := by
  rw [migrated]
  exact incorrectCall_lift noStatic

end Popcount128

end Riscfree.RV32.Legacy
