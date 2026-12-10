import Riscfree.RV32.StackBudget

/-!
# Fixed-address call verification

The artifact describes a single load image. The behavioral contract interprets
caller arguments and state independently of that image. All admitted machine
calls obey the same trace, memory and stack rules.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

structure ByteRange where
  start : Nat
  size : Nat
  deriving BEq, Repr

def ByteRange.contains (range : ByteRange) (address width : Nat) : Prop :=
  0 < width ∧ range.start ≤ address ∧ address + width ≤ range.start + range.size

def ByteRange.disjoint (first second : ByteRange) : Prop :=
  first.size = 0 ∨ second.size = 0 ∨
    first.start + first.size ≤ second.start ∨ second.start + second.size ≤ first.start

/-- Each naturally aligned access of width 1, 2 or 4 within the range matches
one readable and writable PMA region. Validity is checked at each access width,
not only per byte: a word whose bytes are individually mapped can still span
two PMA regions. An empty range needs no mapping. -/
def ByteRange.Accessible (range : ByteRange) (machine : Machine) : Prop :=
  ∀ address width, width ∈ [1, 2, 4] → address % width = 0 → range.contains address width →
    ∃ regions region,
      Sail.readReg Register.pma_regions machine = .ok regions machine ∧
      matching_pma regions (.Physaddr (BitVec.ofNat 34 address)) width = some region ∧
      region.attributes.readable = true ∧ region.attributes.writable = true

structure ConstantData where
  address : Nat
  bytes : List UInt8

def ConstantData.range (data : ConstantData) : ByteRange := ⟨data.address, data.bytes.length⟩

structure ConstantData.Loaded (data : ConstantData) (machine : Machine) : Prop where
  fits : data.address + data.bytes.length ≤ 2 ^ 32
  bytes : ∀ index value, data.bytes[index]? = some value →
    machine.mem[data.address + index]? = some (BitVec.ofNat 8 value.toNat)
  readable : ∀ address width, width ∈ [1, 2, 4] → address % width = 0 →
    data.range.contains address width →
    ∃ regions region,
      Sail.readReg Register.pma_regions machine = .ok regions machine ∧
      matching_pma regions (.Physaddr (BitVec.ofNat 34 address)) width = some region ∧
      region.attributes.readable = true

/-- Absolute entry, exact code and constant data, protected (read-only or
executable) ELF load ranges, and writable non-executable static ELF load ranges
(`.data` and `.bss`). The checker independently binds each field to the
executable and its ELF segment flags. -/
structure ExecutableImage where
  entry : BitVec 32
  program : Program
  constants : Option ConstantData
  reserved : List ByteRange
  writableStatic : List ByteRange := []

/-- Every ELF load range of the image: both protected (read-only or executable)
and writable static (`.data` and `.bss`) segments. -/
def ExecutableImage.allLoadRanges (image : ExecutableImage) : List ByteRange :=
  image.reserved ++ image.writableStatic

/-- A caller-supplied byte range with the routine's access grants. `read` and
`write` are the only permissions; `callPolicy` derives the routine's accesses
from them alone.

`owned` says that the caller holds the range as one exclusively held, valid
mutable allocation under the supported machine model: it lies outside the
stack and every protected (executable or read-only) ELF load range (it may
reside in writable static storage such as `.data` or `.bss`), it is disjoint
from every other owned range, and every naturally aligned access of width 1, 2
or 4 within it matches a readable and writable PMA region
(`MachineEntry.allocations`). Ownership alone permits no read or write. Express
an allocation as one owned entry and its grants as further entries, owned or
not, that may overlap it. -/
structure CallerRegion where
  range : ByteRange
  read : Bool
  write : Bool
  owned : Bool := false

/-- Contract-owned definitions of the API. `bind` decodes the ABI arguments
and relates initialized caller memory to the abstract input. `domain`
describes the abstract inputs the reviewer intends to support. -/
structure Behavior (Arguments Input : Type) where
  stackBudget : Nat
  domain : Input → Prop
  regions : Arguments → List CallerRegion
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

/-- Runtime, ABI and ownership premises shared by all contracts. An actual
load or store must also retire in Sail with its effective width and address.
Read-only views may alias each other. Each API reviews any additional
argument-to-argument aliasing constraints as part of its binding. -/
structure MachineEntry (image : ExecutableImage) (resume sp : BitVec 32) (stackBytes : Nat)
    (regions : List CallerRegion) (machine : Machine) : Prop where
  call : CallEntry image.program image.entry resume sp stackBytes machine
  multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1
  constantsLoaded : ∀ data ∈ image.constants, data.Loaded machine
  /-- The stack is disjoint from every ELF load range, including protected
  segments and writable static storage (`.data` and `.bss`). -/
  stackOwned : ∀ load ∈ image.allLoadRanges, load.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩
  /-- Every caller region fits in 32-bit space and is disjoint from the stack;
  every writable caller region is disjoint from protected (executable or
  read-only) image memory. Writable caller regions may lie in writable static
  storage (`.data` or `.bss`). -/
  callerOwned : ∀ region ∈ regions, region.range.start + region.range.size ≤ 2 ^ 32 ∧
    region.range.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩ ∧
    (region.write = true → ∀ reserved ∈ image.reserved, reserved.disjoint region.range)
  /-- Each owned allocation lies outside every protected (executable or
  read-only) ELF load range and is valid memory at every supported access
  width. It may reside in writable static storage (`.data` or `.bss`). -/
  allocations : ∀ region ∈ regions, region.owned = true →
    (∀ reserved ∈ image.reserved, reserved.disjoint region.range) ∧ region.range.Accessible machine
  /-- Distinct owned allocations do not overlap. -/
  allocationsSeparate : ((regions.filter (·.owned)).map (·.range)).Pairwise ByteRange.disjoint

def Admissible {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) (args : Arguments) (input : Input)
    (resume sp : BitVec 32) (machine : Machine) : Prop :=
  behavior.domain input ∧ behavior.bind machine args input ∧
    MachineEntry image resume sp stackBytes (behavior.regions args) machine

def CorrectCall {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) : Prop :=
  ∀ args input resume sp machine, Admissible behavior image stackBytes args input resume sp machine →
    ∃ count final,
      CallResult (image.program.images image.entry) (StackRange.below sp stackBytes)
        (callPolicy image (StackRange.below sp stackBytes) (behavior.regions args))
        resume count machine final ∧ behavior.post args input machine final

def CoversDomain {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) : Prop :=
  ∀ input, behavior.domain input →
    ∃ args resume sp machine, Admissible behavior image stackBytes args input resume sp machine

/-- The checker requires this exact type for the same contract and artifact
used by the approval and ELF checks and a literal proven stack bound. -/
structure VerifiedCall {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) : Prop where
  budget : stackBytes ≤ behavior.stackBudget
  boundedBudget : behavior.stackBudget ≤ maxStackBudget
  correct : CorrectCall behavior image stackBytes
  inhabited : ∃ input, behavior.domain input
  coverage : CoversDomain behavior image stackBytes

/-- The exact approved behavior and linked image admit no certificate at any
stack requirement. A refutation at one candidate stack size is insufficient. -/
def IncorrectCall {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) : Prop :=
  ∀ stackBytes, ¬ VerifiedCall behavior image stackBytes

/-! ## Callers that supply the reviewed budget

A certificate's correctness clause names the implementation's own stack
requirement. A caller that supplies more stack, up to the reviewed budget,
satisfies the entry premises for the smaller requirement, so the certificate
applies to every caller that supplies `behavior.stackBudget` bytes. -/

/-- Disjointness persists when the second range's endpoints move inward.
An empty outer range forces the inner range to be empty as well. -/
theorem ByteRange.disjointRightSubrange {first outer inner : ByteRange}
    (apart : first.disjoint outer) (startsAfter : outer.start ≤ inner.start)
    (endsBefore : inner.start + inner.size ≤ outer.start + outer.size) :
    first.disjoint inner := by
  rcases apart with emptyFirst | emptyOuter | before | after
  · exact Or.inl emptyFirst
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (Nat.le_trans before startsAfter)))
  · exact Or.inr (Or.inr (Or.inr (Nat.le_trans endsBefore after)))

/-- A range disjoint from the `large` bytes below `sp` is disjoint from the
`small` bytes below it. -/
theorem ByteRange.disjointBelow {range : ByteRange} {sp : BitVec 32} {small large : Nat}
    (le : small ≤ large) (fits : large ≤ sp.toNat)
    (disjoint : range.disjoint ⟨sp.toNat - large, large⟩) :
    range.disjoint ⟨sp.toNat - small, small⟩ := by
  apply ByteRange.disjointRightSubrange disjoint (Nat.sub_le_sub_left le _)
  simp only [Nat.sub_add_cancel (Nat.le_trans le fits), Nat.sub_add_cancel fits]
  exact Nat.le_refl _

theorem MachineEntry.shrink {image : ExecutableImage} {resume sp : BitVec 32}
    {small large : Nat} {regions : List CallerRegion} {machine : Machine} (le : small ≤ large)
    (entry : MachineEntry image resume sp large regions machine) :
    MachineEntry image resume sp small regions machine where
  call := entry.call.shrink le
  multiply := entry.multiply
  constantsLoaded := entry.constantsLoaded
  stackOwned := fun load member =>
    ByteRange.disjointBelow le entry.call.stackFits (entry.stackOwned load member)
  callerOwned := fun region member =>
    have owned := entry.callerOwned region member
    ⟨owned.1, ByteRange.disjointBelow le entry.call.stackFits owned.2.1, owned.2.2⟩
  allocations := entry.allocations
  allocationsSeparate := entry.allocationsSeparate

/-- With no owned region, both allocation clauses hold trivially. Existing
contracts list no owned region, so their entry premises are unchanged. -/
theorem MachineEntry.allocations_of_unowned {image : ExecutableImage} {regions : List CallerRegion}
    {machine : Machine} (unowned : ∀ region ∈ regions, region.owned = false) :
    (∀ region ∈ regions, region.owned = true →
      (∀ reserved ∈ image.reserved, reserved.disjoint region.range) ∧ region.range.Accessible machine) ∧
    ((regions.filter (·.owned)).map (·.range)).Pairwise ByteRange.disjoint := by
  have empty : regions.filter (·.owned) = [] := by
    rw [List.filter_eq_nil_iff]
    intro region member
    simp [unowned region member]
  refine ⟨fun region member owned => ?_, by simp [empty]⟩
  rw [unowned region member] at owned
  exact absurd owned (by decide)

theorem Admissible.shrink {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image : ExecutableImage} {small large : Nat} {args : Arguments} {input : Input}
    {resume sp : BitVec 32} {machine : Machine} (le : small ≤ large)
    (admissible : Admissible behavior image large args input resume sp machine) :
    Admissible behavior image small args input resume sp machine :=
  ⟨admissible.1, admissible.2.1, admissible.2.2.shrink le⟩

/-- What every caller that supplies the reviewed budget gets: the call
returns with the postcondition, and its trace, stores and stack reads stay
within the implementation's proven requirement, which is at most the budget. -/
theorem VerifiedCall.forBudget {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image : ExecutableImage} {stackBytes : Nat} (verified : VerifiedCall behavior image stackBytes)
    {args : Arguments} {input : Input} {resume sp : BitVec 32} {machine : Machine}
    (admissible : Admissible behavior image behavior.stackBudget args input resume sp machine) :
    stackBytes ≤ behavior.stackBudget ∧ ∃ count final,
      CallResult (image.program.images image.entry) (StackRange.below sp stackBytes)
        (callPolicy image (StackRange.below sp stackBytes) (behavior.regions args))
        resume count machine final ∧ behavior.post args input machine final :=
  ⟨verified.budget, verified.correct args input resume sp machine (admissible.shrink verified.budget)⟩

end Riscfree.RV32
