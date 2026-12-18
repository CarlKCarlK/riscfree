import Riscfree.RV32.LinkedCalls
import Riscfree.RV32.Compose.Prepare
import Riscfree.RV32.Compose.RegPresence

/-!
# Generic composition of any verified routine at a compiled `CallSite`

Generalizes `Helpers.Memmove.callAtSite` to any routine certified by
`CorrectCall calleeBehavior calleeImage calleeStack`, without reopening the
callee's machine-code proof and without narrowing the shared `MachineEntry`
contract.

Given a compiled caller at `outerEntry : MachineEntry outerImage resume sp
(callerBytes + calleeStack) outerRegions machine` that has executed its own
compiled instructions to reach a `CallSite` targeting `calleeImage`:

the caller applies `calleeCorrect` to the machine it has reached, and
`CallSite.spliceResult` joins the callee's result to the caller's own trace.
`CalleeInProgram` says that the callee is part of the caller's linked program,
which supplies its loaded code and constant data and keeps the return address
outside the callee.
-/

namespace Riscfree.RV32.Compose

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

/-- Witness that `calleeImage`'s linked code images sit in the helper list of
`outerImage` and that its ELF load ranges are covered by `outerImage`'s. -/
structure CalleeInProgram (outerImage calleeImage : ExecutableImage) : Prop where
  imagesInTail : ∀ img ∈ calleeImage.program.images calleeImage.entry,
    img ∈ (outerImage.program.images outerImage.entry).tail
  disjoint : calleeImage.program.Disjoint calleeImage.entry
  allLoadsCovered : RangesCovered calleeImage.allLoadRanges outerImage.allLoadRanges

theorem CalleeInProgram.imagesSubset {outerImage calleeImage : ExecutableImage}
    (placement : CalleeInProgram outerImage calleeImage) :
    ∀ img ∈ calleeImage.program.images calleeImage.entry,
      img ∈ outerImage.program.images outerImage.entry :=
  fun img member => List.mem_cons_of_mem _ (placement.imagesInTail img member)

theorem CalleeInProgram.continuationOutside {outerImage calleeImage : ExecutableImage}
    {cont : BitVec 32} (placement : CalleeInProgram outerImage calleeImage)
    (outerDisjoint : outerImage.program.Disjoint outerImage.entry)
    (contInMain : outerImage.entry.toNat ≤ cont.toNat ∧
      cont.toNat < outerImage.entry.toNat + 4 * outerImage.program.main.length) :
    ¬ calleeImage.program.text calleeImage.entry cont.toNat := by
  intro ⟨image, member, low, high⟩
  have headApart := (List.pairwise_cons.mp outerDisjoint).1
  have apart := headApart image (placement.imagesInTail image member)
  dsimp only at apart
  omega

/-- A permitted caller write cannot reach a protected ELF byte. -/
theorem _root_.Riscfree.RV32.MachineEntry.keepsReserved {image : ExecutableImage}
    {resume sp : BitVec 32} {bytes : Nat} {regions : List CallerRegion}
    {machine reached : Machine}
    (entry : MachineEntry image resume sp bytes regions machine)
    (frame : MemoryFrame (callPolicy image (StackRange.below sp bytes) regions) machine reached)
    {byte : Nat} (inReserved : ∃ range ∈ image.reserved, range.contains byte 1) :
    reached.mem[byte]? = machine.mem[byte]? := by
  obtain ⟨range, member, inside⟩ := inReserved
  apply frame byte
  rintro address width ⟨_, inStack | ⟨region, regionMember, write, inRegion⟩⟩ low high
  · have apart := entry.stackOwned range (List.mem_append_left _ member)
    simp only [ByteRange.disjoint, ByteRange.contains, StackRange.below, StackRange.contains]
      at apart inside inStack
    omega
  · have apart := (entry.callerOwned region regionMember).2.2 write range member
    simp only [ByteRange.disjoint, ByteRange.contains] at apart inside inRegion
    omega

/-- Code and constant data needed by a callee are loaded on the caller's
actual reached state. The image premise includes all transitive helpers. -/
theorem CalleeInProgram.loadedAt
    {outerImage calleeImage : ExecutableImage}
    {resume sp : BitVec 32} {outerStack : Nat} {outerRegions : List CallerRegion}
    {machine entered : Machine}
    (placement : CalleeInProgram outerImage calleeImage)
    (reservedCovered : RangesCovered calleeImage.reserved outerImage.reserved)
    (wellFormed : ImageWellFormed calleeImage)
    (entry : MachineEntry outerImage resume sp outerStack outerRegions machine)
    (constants : ∀ data ∈ calleeImage.constants, data ∈ outerImage.constants)
    (samePma : SamePma machine entered)
    (frame : MemoryFrame
      (callPolicy outerImage (StackRange.below sp outerStack) outerRegions)
      machine entered) :
    ProgramLoaded calleeImage entered := by
  apply ProgramLoaded.transfer wellFormed
    ⟨fun img member => entry.call.loaded img (placement.imagesSubset img member),
     fun data member => entry.constantsLoaded data (constants data member)⟩ samePma
  rintro byte ⟨range, member, inside⟩
  exact MachineEntry.keepsReserved entry frame (reservedCovered byte ⟨range, member, inside⟩)

/-- Reload a callee's logical image at the end of any verified caller prefix.
Writes permitted by the caller's policy, including writes to its own data,
can occur anywhere in the prefix. -/
theorem CalleeInProgram.loadedAfterTrace {outerImage calleeImage : ExecutableImage}
    {resume sp : BitVec 32} {outerStack steps : Nat} {regions : List CallerRegion}
    {machine entered : Machine}
    (placement : CalleeInProgram outerImage calleeImage)
    (reservedCovered : RangesCovered calleeImage.reserved outerImage.reserved)
    (wellFormed : ImageWellFormed calleeImage)
    (entry : MachineEntry outerImage resume sp outerStack regions machine)
    (constants : ∀ data ∈ calleeImage.constants, data ∈ outerImage.constants)
    (samePma : SamePma machine entered)
    (earlier : LinkedTrace (outerImage.program.images outerImage.entry) (StackRange.below sp outerStack)
      (callPolicy outerImage (StackRange.below sp outerStack) regions) resume steps machine entered) :
    ProgramLoaded calleeImage entered :=
  placement.loadedAt reservedCovered wellFormed entry constants samePma earlier.frame

/-- The callee's stack lies below the caller's frame and within the caller's
overall budget. This applies equally when the callee itself calls helpers. -/
theorem StackSlot.child {outerLoads childLoads : List ByteRange} {sp : BitVec 32}
    {outerBytes localBytes childBytes : Nat} {machine entered : Machine}
    (parent : StackSlot outerLoads sp outerBytes machine)
    (covered : RangesCovered childLoads outerLoads)
    (budget : localBytes + childBytes ≤ outerBytes)
    (localAligned : localBytes % 16 = 0)
    (samePma : SamePma machine entered) :
    StackSlot childLoads (sp - BitVec.ofNat 32 localBytes) childBytes entered := by
  have combined := parent.frameFits.shrink budget
  have fits := combined.le
  have aligned := StackRange.childAtBelow fits parent.aligned localAligned
  have subNat : (sp - BitVec.ofNat 32 localBytes).toNat = sp.toNat - localBytes := by
    have bound := sp.isLt
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))]
    simp only [BitVec.toNat_ofNat]
    omega
  have sub : ByteRange.subrange (StackSlot.byteRange (sp - BitVec.ofNat 32 localBytes) childBytes)
      (StackSlot.byteRange sp outerBytes) := by
    simp only [ByteRange.subrange, StackSlot.byteRange, subNat]
    omega
  have outer := StackRange.belowSubrange (top := sp) budget
  have nested := And.intro (Nat.le_trans outer.1 aligned.1.1) (Nat.le_trans aligned.1.2 outer.2)
  refine ⟨aligned.2.2, ?_, ?_, ?_⟩
  · rw [subNat]
    unfold StackFits at *
    omega
  · intro address width supported aligned inside
    exact stackAccessible_ofPma parent.accessible samePma address width supported aligned
      (StackRange.containsParent nested inside)
  · intro range member
    exact ByteRange.disjoint_rightSubrange
      (ByteRange.disjoint_of_covered covered parent.outsideLoads range member) sub

/-- Establish the ordinary entry contract for a compiled call step. The ABI
argument values come from the reached state, supplied by the caller proof. -/
theorem CallSite.callSetup {outerImage calleeImage : ExecutableImage}
    {resume cont sp : BitVec 32} {outerStack callerBytes calleeStack : Nat}
    {outerRegions : List CallerRegion} {outerPolicy : AccessPolicy}
    {arguments : List (BitVec 32)} {machine beforeCall entered : Machine}
    (outerEntry : MachineEntry outerImage resume sp outerStack outerRegions machine)
    (placement : CalleeInProgram outerImage calleeImage)
    (site : CallSite (outerImage.program.images outerImage.entry)
      (StackRange.below sp outerStack) outerPolicy resume cont
      ⟨calleeImage.entry, calleeImage.program.main⟩ beforeCall entered)
    (budget : callerBytes + calleeStack ≤ outerStack)
    (localAligned : callerBytes % 16 = 0)
    (contAligned : cont.toNat % 4 = 0)
    (contInMain : outerImage.entry.toNat ≤ cont.toNat ∧
      cont.toNat < outerImage.entry.toNat + 4 * outerImage.program.main.length)
    (enteredSp : entered.regs.get? Register.x2 = some (sp - BitVec.ofNat 32 callerBytes))
    (passes : Passes entered arguments)
    (registers : IntegerRegistersPresent entered)
    (samePma : SamePma machine entered) :
    CallSetup calleeImage cont (sp - BitVec.ofNat 32 callerBytes) calleeStack arguments entered :=
  ⟨site.entryPC, site.entryNextPC, site.link, enteredSp, passes, registers,
    (StackSlot.ofEntry outerEntry).child placement.allLoadsCovered budget localAligned samePma,
    ⟨contAligned, placement.continuationOutside outerEntry.call.disjoint contInMain⟩⟩

/-- Splice an already-certified callee `CallResult` (for example one obtained
directly from a data structure's contract, as `CallContract.returns` gives it) into a compiled
caller's `LinkedTrace` at `site`, without re-proving admissibility or invoking
`CorrectCall` directly. -/
theorem CallSite.spliceResult
    {outerImage calleeImage : ExecutableImage}
    {resume cont sp : BitVec 32} {outerStack callerBytes calleeStack steps : Nat}
    {outerRegions calleeRegions : List CallerRegion} {outerPolicy : AccessPolicy}
    {calleeMain : LinkedImage} {machine beforeCall entered returned : Machine}
    (outerEntry : MachineEntry outerImage resume sp outerStack outerRegions machine)
    (placement : CalleeInProgram outerImage calleeImage)
    (site : CallSite (outerImage.program.images outerImage.entry)
      (StackRange.below sp outerStack) outerPolicy
      resume cont calleeMain beforeCall entered)
    (stackBudgetFits : callerBytes + calleeStack ≤ outerStack)
    (callerAligned : callerBytes % 16 = 0)
    (enteredSp : entered.regs.get? Register.x2 = some (sp - BitVec.ofNat 32 callerBytes))
    (enteredRegisters : IntegerRegistersPresent entered)
    (policyAllows :
      (callPolicy calleeImage (StackRange.below (sp - BitVec.ofNat 32 callerBytes) calleeStack)
        calleeRegions).refines outerPolicy)
    (childResult : CallResult (calleeImage.program.images calleeImage.entry)
      (StackRange.below (sp - BitVec.ofNat 32 callerBytes) calleeStack)
      (callPolicy calleeImage (StackRange.below (sp - BitVec.ofNat 32 callerBytes) calleeStack)
        calleeRegions)
      cont steps entered returned) :
    (∀ {after : Nat} {final : Machine},
      LinkedTrace (outerImage.program.images outerImage.entry)
        (StackRange.below sp outerStack) outerPolicy
        resume after returned final →
      LinkedTrace (outerImage.program.images outerImage.entry)
        (StackRange.below sp outerStack) outerPolicy
        resume (1 + steps + after) beforeCall final) ∧
    returned.regs.get? Register.x2 = some (sp - BitVec.ofNat 32 callerBytes) ∧
    IntegerRegistersPresent returned := by
  let sp' := sp - BitVec.ofNat 32 callerBytes
  have stackFits := outerEntry.call.stackFits
  have spAligned := outerEntry.call.stackAligned
  have exactNested : (StackRange.below sp' calleeStack).childAt
      (StackRange.below sp (callerBytes + calleeStack)) sp' :=
    StackRange.childAtBelow (Nat.le_trans stackBudgetFits stackFits) spAligned callerAligned
  have nested : (StackRange.below sp' calleeStack).childAt
      (StackRange.below sp outerStack) sp' :=
    ⟨⟨Nat.le_trans (Nat.sub_le_sub_left stackBudgetFits sp.toNat) exactNested.1.1,
        exactNested.1.2⟩,
      exactNested.2.1, exactNested.2.2⟩
  have subset := placement.imagesSubset
  refine ⟨fun callerAfter =>
    (CallSite.compose site childResult callerAfter subset enteredSp nested policyAllows
      (fun img member idx => outerEntry.call.beforeResume (subset img member) idx)).1,
    childResult.registers.stack.trans enteredSp,
    CallResult.preservesIntegerRegisters childResult enteredRegisters⟩

end Riscfree.RV32.Compose
