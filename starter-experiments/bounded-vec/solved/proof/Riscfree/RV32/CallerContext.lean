import Riscfree.RV32.OutcomeTrace
import Riscfree.RV32.ByteCalls
import Riscfree.RV32.Entry

/-!
# Snapshots, contexts and permissions for non-leaf routines

A routine that saves callee-saved registers and calls a helper tracks the
return address and the stack pointer in its snapshot. These lemmas resume a
snapshot after a separately proved call, build a `WordContext` for any image
of a fixed executable, and bundle the physical permission of each data
access with the statement's access policy.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

/-! ## Register presence -/

theorem IntegerRegistersPresent.write {machine : Machine} (present : IntegerRegistersPresent machine)
    (key : Register) (value : RegisterType key) :
    IntegerRegistersPresent (write_reg_state machine key value) := by
  intro index nonzero
  by_cases same : key = reg_of_fin index
  · subst same
    exact ⟨value, writeReg_get_same _⟩
  · rw [readUnchanged _ _ same]
    exact present index nonzero

theorem IntegerRegistersPresent.writeTracked {machine : Machine}
    (present : IntegerRegistersPresent machine) (registers : List (Fin 32)) (value : Fin 32 → BitVec 32) :
    IntegerRegistersPresent (Riscfree.RV32.writeTracked registers value machine) := by
  induction registers with
  | nil => exact present
  | cons index rest previous => exact previous.write _ _

theorem IntegerRegistersPresent.sync {S : Type} [RegisterView S] {frame : Machine}
    (present : IntegerRegistersPresent frame) (base : BitVec 32) (state : S) :
    IntegerRegistersPresent (Riscfree.RV32.sync base frame state) :=
  ((present.writeTracked _ _).write _ _).write _ _

theorem IntegerRegistersPresent.withMem {machine : Machine} (present : IntegerRegistersPresent machine)
    (memory : ByteMemory) : IntegerRegistersPresent { machine with mem := memory } := present

theorem IntegerRegistersPresent.sameRegs {first second : Machine}
    (present : IntegerRegistersPresent first) (same : second.regs = first.regs) :
    IntegerRegistersPresent second := by
  intro index nonzero
  rw [same]
  exact present index nonzero

/-! ## Rewriting synchronized states -/

-- Writing a tracked register below the tracked writes has no effect.
theorem writeTrackedAbsorb {registers : List (Fin 32)} {frame : Machine}
    (value : Fin 32 → BitVec 32) {index : Fin 32} (written : BitVec 32)
    (distinct : registers.Nodup) (nonzero : (0 : Fin 32) ∉ registers) (member : index ∈ registers) :
    writeTracked registers value (writeX frame index written) = writeTracked registers value frame := by
  induction registers with
  | nil => simp at member
  | cons head rest previous =>
    simp only [List.nodup_cons] at distinct
    simp only [List.mem_cons, not_or] at nonzero member
    simp only [writeTracked]
    by_cases same : index = head
    · subst same
      have outside : ∀ other ∈ rest, reg_of_fin other ≠ reg_of_fin index := by
        intro other inside equal
        have otherNonzero : other ≠ 0 := fun zero => nonzero.2 (zero ▸ inside)
        exact regOfFinInjective otherNonzero (Ne.symm nonzero.1)
          (fun eq => distinct.1 (eq ▸ inside)) equal
      unfold writeX
      rw [writeTrackedWrite _ _ _ outside, writeOverwrite]
    · rw [previous distinct.2 nonzero.2 (member.resolve_left same)]

theorem syncWriteTracked {S : Type} [RegisterView S] (base : BitVec 32) (frame : Machine) (state : S)
    {index : Fin 32} (written : BitVec 32) (member : index ∈ tracked S) :
    sync base (writeX frame index written) state = sync base frame state := by
  simp only [sync]
  rw [writeTrackedAbsorb _ _ RegisterView.distinct RegisterView.nonzero member]

/-- The same register values seen from another base. -/
theorem syncRebase {S : Type} [RegisterView S] {first second : BitVec 32} (frame : Machine)
    {state other : S} (sameValue : ∀ index ∈ tracked S,
      RegisterView.value state index = RegisterView.value other index)
    (samePC : first + RegisterView.pc state = second + RegisterView.pc other) :
    sync first frame state = sync second frame other := by
  simp only [sync]
  rw [writeTrackedCongr sameValue, samePC]

/-! ## Resuming a caller after a child call -/

/-- A child call preserves the processor state used by the Sail step lemmas. -/
theorem RegisterFrame.machineState {first last : Machine} (same : RegisterFrame first last)
    (mode : MachineState first) : MachineState last := by
  apply mode.transfer
  intro key notX notPC notNext
  apply same
  simp only [CallClobbered, List.mem_cons, List.not_mem_nil, or_false]
  push_neg
  exact ⟨notPC, notNext, (notX 1).symm, (notX 5).symm, (notX 6).symm, (notX 7).symm,
    (notX 10).symm, (notX 11).symm, (notX 12).symm, (notX 13).symm, (notX 14).symm,
    (notX 15).symm, (notX 16).symm, (notX 17).symm, (notX 28).symm, (notX 29).symm,
    (notX 30).symm, (notX 31).symm⟩

/-- The frame used for caller snapshots can hold the outer return address.
Synchronizing with the actual snapshot restores the live value of `ra`. -/
def resumeFrame (final : Machine) (outerReturn : BitVec 32) : Machine :=
  writeX final 1 outerReturn

theorem syncResumeFrame {S : Type} [RegisterView S] (base : BitVec 32) (final : Machine)
    (state : S) (outerReturn : BitVec 32) (tracksLink : (1 : Fin 32) ∈ tracked S) :
    sync base (resumeFrame final outerReturn) state = sync base final state :=
  syncWriteTracked base final state outerReturn tracksLink

theorem MachineState.resumeFrame {final : Machine}
    (state : MachineState final) (outerReturn : BitVec 32) :
    MachineState (Riscfree.RV32.resumeFrame final outerReturn) :=
  state.transfer fun _ notX _ _ => readUnchanged _ _ (notX 1)

/-! ## Data permissions -/

/-- A naturally aligned access of `width` bytes at a physical address with
the PMA attribute it needs. -/
def AccessPermission (frame : Machine) (address width : Nat) (write : Bool) : Prop :=
  address % width = 0 ∧ address + width ≤ 2 ^ 32 ∧ ∃ regions region,
    frame.regs.get? Register.pma_regions = some regions ∧
    matching_pma regions (.Physaddr (BitVec.ofNat 34 address)) width = some region ∧
    (if write then region.attributes.writable else region.attributes.readable) = true

/-- The accesses of `policy` that also have their physical permission. -/
def PmaPolicy (frame : Machine) (policy : AccessPolicy) : AccessPolicy :=
  ⟨fun address width => policy.read address width ∧ AccessPermission frame address width false,
   fun address width => policy.write address width ∧ AccessPermission frame address width true⟩

theorem PmaPolicy.refines (frame : Machine) (policy : AccessPolicy) :
    (PmaPolicy frame policy).refines policy :=
  ⟨fun _ _ allowed => allowed.1, fun _ _ allowed => allowed.1⟩

/-- Forget the physical permission witnesses while keeping the exact trace,
including its stop address. -/
theorem LinkedTrace.forgetPma {images : List LinkedImage} {range : StackRange}
    {origin : Machine} {policy : AccessPolicy} {stop : BitVec 32}
    {count : Nat} {first last : Machine}
    (trace : LinkedTrace images range (PmaPolicy origin policy) stop count first last) :
    LinkedTrace images range policy stop count first last := by
  induction trace with
  | done machine sp => exact .done machine sp
  | next image member index pc beforeStop sp mode fetched decoded retired access _ rest =>
    exact .next image member index pc beforeStop sp mode fetched decoded retired
      (access.weaken (PmaPolicy.refines origin policy)) rest

private theorem physicalAddress (address : BitVec 32) :
    address.setWidth 34 = BitVec.ofNat 34 address.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem AccessPermission.word {origin frame : Machine} {address : BitVec 32} {write : Bool}
    (permission : AccessPermission origin address.toNat 4 write)
    (samePma : frame.regs.get? Register.pma_regions = origin.regs.get? Register.pma_regions) :
    WordPermission frame address write := by
  obtain ⟨aligned, _, regions, region, read, matched, attr⟩ := permission
  exact ⟨regions, region, samePma.trans read, (physicalAddress address).symm ▸ matched,
    attr, aligned⟩

theorem AccessPermission.byte {origin frame : Machine} {address : BitVec 32} {write : Bool}
    (permission : AccessPermission origin address.toNat 1 write)
    (samePma : frame.regs.get? Register.pma_regions = origin.regs.get? Register.pma_regions) :
    BytePermission frame address write := by
  obtain ⟨_, _, regions, region, read, matched, attr⟩ := permission
  exact ⟨regions, region, samePma.trans read, (physicalAddress address).symm ▸ matched, attr⟩

/-! ## Contexts for the images of a fixed executable -/

/-- A text range of the program that lies in one reserved load range. -/
def ReservedText (image : ExecutableImage) (text : LinkedImage) : Prop :=
  ∃ reserved ∈ image.reserved, ∀ byte, text.base.toNat ≤ byte →
    byte < text.base.toNat + 4 * text.code.length → reserved.contains byte 1

/-- Writes the statement's policy allows miss every byte of a program image. -/
theorem callPolicyImmutableWidth {image : ExecutableImage} {regions : List CallerRegion}
    {resume sp : BitVec 32} {stackBytes : Nat} {machine : Machine}
    (entry : MachineEntry image resume sp stackBytes regions machine)
    {text large : LinkedImage} (member : large ∈ image.program.images image.entry)
    (isPrefix : text.PrefixOf large) (reserved : ReservedText image text) :
    ∀ address width, (callPolicy image (StackRange.below sp stackBytes) regions).write address width →
      ∀ byte, text.base.toNat ≤ byte → byte < text.base.toNat + 4 * text.code.length →
        byte < address ∨ address + width ≤ byte := by
  rintro address width ⟨_, onStack | writable⟩ byte low high
  · by_contra inside
    have programText : image.program.text image.entry byte := by
      refine ⟨large, member, ?_, ?_⟩
      · rw [← isPrefix.1]; exact low
      · have := isPrefix.2.length_le
        rw [← isPrefix.1]
        omega
    apply entry.call.textOutsideStack byte programText
    obtain ⟨_, first, last⟩ := onStack
    exact ⟨by decide, by omega, by omega⟩
  · obtain ⟨region, listed, allowed, owns⟩ := writable
    obtain ⟨range, rangeMember, contains⟩ := reserved
    obtain ⟨_, loadFirst, loadLast⟩ := contains byte low high
    obtain ⟨_, first, last⟩ := owns
    have apart := (entry.callerOwned region listed).2.2 allowed range rangeMember
    rcases apart with h | h | h | h <;> omega

theorem callPolicyImmutable {image : ExecutableImage} {regions : List CallerRegion}
    {resume sp : BitVec 32} {stackBytes : Nat} {machine : Machine}
    (entry : MachineEntry image resume sp stackBytes regions machine)
    {text large : LinkedImage} (member : large ∈ image.program.images image.entry)
    (isPrefix : text.PrefixOf large) (reserved : ReservedText image text) :
    ∀ address, (callPolicy image (StackRange.below sp stackBytes) regions).write address 4 →
      ∀ byte, text.base.toNat ≤ byte → byte < text.base.toNat + 4 * text.code.length →
        byte < address ∨ address + 4 ≤ byte :=
  fun address => callPolicyImmutableWidth entry member isPrefix reserved address 4

/-- A child trace using the caller's policy leaves all reserved caller text
unchanged, even when the child writes individual bytes. -/
theorem callTextPreserved {image : ExecutableImage} {regions : List CallerRegion}
    {resume sp : BitVec 32} {stackBytes : Nat} {origin first last : Machine}
    (entry : MachineEntry image resume sp stackBytes regions origin)
    (memory : MemoryFrame (PmaPolicy origin
      (callPolicy image (StackRange.below sp stackBytes) regions)) first last)
    {text : LinkedImage} (member : text ∈ image.program.images image.entry)
    (reserved : ReservedText image text) :
    ∀ byte, text.base.toNat ≤ byte → byte < text.base.toNat + 4 * text.code.length →
      last.mem[byte]? = first.mem[byte]? := by
  intro byte low high
  apply memory
  intro address width allowed firstByte lastByte
  have apart := callPolicyImmutableWidth entry member (LinkedImage.prefixOfSelf text)
    reserved address width allowed.1 byte low high
  omega

/-- A `WordContext` for an image of the executable, or a prefix of one, at a
machine whose PMA register is the entry machine's. -/
theorem pmaContext {image : ExecutableImage} {regions : List CallerRegion}
    {resume sp : BitVec 32} {stackBytes : Nat} {origin frame : Machine}
    (entry : MachineEntry image resume sp stackBytes regions origin)
    {text large : LinkedImage} (member : large ∈ image.program.images image.entry)
    (isPrefix : text.PrefixOf large) (reserved : ReservedText image text)
    (mode : MachineMode frame resume)
    (multiply : ∃ misa, Sail.readReg Register.misa frame = .ok misa frame ∧ _get_Misa_M misa = 1#1)
    (loaded : text.loaded frame) (decodes : TableDecodes text.code)
    (uncompressed : ∀ word ∈ text.code, isRVC (word.1.extractLsb' 0 16) = false)
    (samePma : frame.regs.get? Register.pma_regions = origin.regs.get? Register.pma_regions) :
    WordContext text (PmaPolicy origin (callPolicy image (StackRange.below sp stackBytes) regions))
      resume frame where
  mode := mode
  multiply := multiply
  loaded := loaded
  decodeWords := decodes
  uncompressed := uncompressed
  stopOutside := by
    intro index same
    obtain ⟨bound, _⟩ := prefixEntry' isPrefix.2 index.isLt
    have := entry.call.beforeResume member ⟨index.val, bound⟩
    apply this
    rw [← same]
    simp only [LinkedImage.address, isPrefix.1]
  readable := fun address allowed => allowed.2.word samePma
  writable := fun address allowed => allowed.2.word samePma
  immutable := fun address allowed =>
    callPolicyImmutable entry member isPrefix reserved address allowed.1
where
  prefixEntry' {small large : List (BitVec 32 × instruction)} (isPrefix : small <+: large)
      {index : Nat} (inside : index < small.length) : ∃ bound : index < large.length, True :=
    ⟨Nat.lt_of_lt_of_le inside isPrefix.length_le, trivial⟩

/-- `pmaContext` with another stop address, such as the return address of a
call the routine makes. -/
theorem pmaContextAt {image : ExecutableImage} {regions : List CallerRegion}
    {resume sp : BitVec 32} {stackBytes : Nat} {origin frame : Machine}
    (entry : MachineEntry image resume sp stackBytes regions origin)
    {text large : LinkedImage} (member : large ∈ image.program.images image.entry)
    (isPrefix : text.PrefixOf large) (reserved : ReservedText image text)
    {stop : BitVec 32} (mode : MachineMode frame stop)
    (multiply : ∃ misa, Sail.readReg Register.misa frame = .ok misa frame ∧ _get_Misa_M misa = 1#1)
    (loaded : text.loaded frame) (decodes : TableDecodes text.code)
    (uncompressed : ∀ word ∈ text.code, isRVC (word.1.extractLsb' 0 16) = false)
    (samePma : frame.regs.get? Register.pma_regions = origin.regs.get? Register.pma_regions)
    (stopOutside : ∀ index, text.address index ≠ stop) :
    WordContext text (PmaPolicy origin (callPolicy image (StackRange.below sp stackBytes) regions))
      stop frame where
  mode := mode
  multiply := multiply
  loaded := loaded
  decodeWords := decodes
  uncompressed := uncompressed
  stopOutside := stopOutside
  readable := fun _ allowed => allowed.2.word samePma
  writable := fun _ allowed => allowed.2.word samePma
  immutable := fun address allowed =>
    callPolicyImmutable entry member isPrefix reserved address allowed.1

namespace WordContext

variable {image : LinkedImage} {policy : AccessPolicy} {stop : BitVec 32} {frame : Machine}
variable (context : WordContext image policy stop frame)
include context

theorem afterHalfStore (address : Nat) (value : BitVec 16)
    (outside : address + 2 ≤ image.base.toNat ∨ image.base.toNat + 4 * image.code.length ≤ address) :
    WordContext image policy stop (setHalf frame address value) :=
  context.afterMemory _ fun byte low high => storeHalfOutside _ _ _ _ (by omega)

variable {S : Type} [RegisterView S]

theorem sh {range : StackRange} {state next : S} {pointer value : BitVec 32}
    {imm : BitVec 12} {address src : regidx} (index : Fin image.code.length)
    (operation : image.code[index.val].2 = .STORE (imm, src, address, 2))
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (addressRead : read_xreg (regidx_to_fin address) (sync image.base frame state) =
      .ok pointer (sync image.base frame state))
    (sourceRead : read_xreg (regidx_to_fin src) (sync image.base frame state) =
      .ok value (sync image.base frame state))
    (allowed : policy.write (pointer + imm.signExtend 32).toNat 2)
    {regions : List PMA_Region} {region : PMA_Region}
    (regionsRead : frame.regs.get? Register.pma_regions = some regions)
    (matched : matching_pma regions (.Physaddr ((pointer + imm.signExtend 32).setWidth 34)) 2 = some region)
    (writableRegion : region.attributes.writable = true)
    (aligned : (pointer + imm.signExtend 32).toNat % 2 = 0)
    (jumps : Jumps state next (RegisterView.pc state + 4#32))
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base
      (setHalf frame (pointer + imm.signExtend 32).toNat (value.setWidth 16)) next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state)
      (sync image.base (setHalf frame (pointer + imm.signExtend 32).toNat (value.setWidth 16)) next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  have retired := Step.sh fetched decoded addressRead sourceRead
    (context.mode.toMachineState.storeHalf state _ _ _ regions region
      (readReg_succ.mpr regionsRead) matched writableRegion aligned) jumps
  refine context.one index atPC retired ?_ within withinLast
  rw [operation]
  refine .store addressRead allowed fun byte outside => ?_
  rw [syncMem, syncMem]
  exact storeHalfOutside _ _ _ _ (by omega)

/-- A return through a tracked `ra` (`jalr x0, 0(ra)`). -/
theorem retTrackedLocal {range : StackRange} {state next : S} {target : BitVec 32}
    (index : Fin image.code.length)
    (operation : image.code[index.val].2 = .JALR (0, .Regidx 1, .Regidx 0))
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (member : (1 : Fin 32) ∈ tracked S)
    (link : RegisterView.value state 1 = image.base + target)
    (low : (image.base + target) &&& 0xfffffffe = image.base + target)
    (half : (image.base + target)[1] = false)
    (jumps : Jumps state next target)
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base frame next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state) (sync image.base frame next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  obtain ⟨_, misaRead⟩ := context.platform.misaAt state
  obtain ⟨_, cfgRead⟩ := context.platform.mseccfgAt state
  have read : read_xreg (regidx_to_fin (.Regidx 1)) (sync image.base frame state) =
      .ok (image.base + target) (sync image.base frame state) := by
    rw [← link]
    exact syncRead state member
  have stepped := Step.jalr fetched decoded read misaRead (context.platform.privilegeAt state) cfgRead
    (by simp [half]) (by
      rw [show (0 : BitVec 12).signExtend 32 = 0#32 by decide, BitVec.add_zero, BitVec.and_comm]
      exact low.symm)
    jumps
  exact context.pureOne index atPC stepped within withinLast (by rw [operation]; rfl)

end WordContext

end Riscfree.RV32
