import Riscfree.RV32.Fetch

/-!
# Machine execution across linked code images

This is the language- and ABI-independent layer. It describes exact Sail
execution of listed instructions from a set of linked text images, the data
accesses each retired instruction may make, and a stack range that bounds the
stack pointer in every state. It knows nothing of calling conventions or of
which memory a particular routine may use: an `AccessPolicy` says that, and a
routine's statement chooses it. The ABI layer (`Riscfree.RV32.ABI`) and each
routine's statement build on it.

Instruction fetches and data accesses are separate. A trace retires only
instructions listed in its images, fetched at their listed addresses; data
loads and stores are checked against the policy, byte range by byte range,
even when a store writes the value already there or a later store restores it.

The trace and call-composition design follows the multi-image prototype
written for the `opt-level = 0` `popcount128` experiment. See
`specs/stack-budget-spec.md`.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

abbrev Code := List (BitVec 32 × instruction)

/-- All register slots provided by an RV32 hart. Register zero is hardwired. -/
def IntegerRegistersPresent (machine : Machine) : Prop :=
  ∀ index : Fin 32, index ≠ 0 → ∃ value, machine.regs.get? (reg_of_fin index) = some value

/-- Every table entry decodes as listed, including entries no verified call reaches. -/
def TableDecodes (code : Code) : Prop :=
  ∀ (state : Machine)
    (_ : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (_ : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (_ : Sail.readReg Register.misa state = .ok misa state)
    (_ : _get_Misa_M misa = 1#1),
    ∀ entry ∈ code, ext_decode entry.1 state = .ok entry.2 state

/-! ## Images -/

/-- An instruction table placed at an address. -/
structure LinkedImage where
  base : BitVec 32
  code : Code

def LinkedImage.address (image : LinkedImage) (index : Fin image.code.length) : BitVec 32 :=
  image.base + BitVec.ofNat 32 (index.val * 4)

/-- The image's words are in memory, aligned, executable, and within the address space. -/
def LinkedImage.loaded (image : LinkedImage) (state : Machine) : Prop :=
  CodeImage image.code image.base state

/-- A byte of the image's text. -/
def LinkedImage.contains (image : LinkedImage) (address : Nat) : Prop :=
  image.base.toNat ≤ address ∧ address < image.base.toNat + 4 * image.code.length

/-! ## Programs -/

/-- A helper image: an instruction table at a byte offset from the routine's
first instruction. -/
structure Image where
  offset : Int
  code : Code

/-- The code a call may execute: the routine's own table, entered at its first
instruction, and the helper images it calls. -/
structure Program where
  main : Code
  helpers : List Image := []

/-- The program's images with the routine at `base`. -/
def Program.images (program : Program) (base : BitVec 32) : List LinkedImage :=
  ⟨base, program.main⟩ ::
    program.helpers.map fun helper => ⟨base + BitVec.ofInt 32 helper.offset, helper.code⟩

/-- A byte of the program's text. -/
def Program.text (program : Program) (base : BitVec 32) (address : Nat) : Prop :=
  ∃ image ∈ program.images base, image.contains address

/-- The images' byte ranges do not overlap. -/
def Program.Disjoint (program : Program) (base : BitVec 32) : Prop :=
  (program.images base).Pairwise fun first second =>
    first.base.toNat + 4 * first.code.length ≤ second.base.toNat ∨
      second.base.toNat + 4 * second.code.length ≤ first.base.toNat

/-- Every image of the program decodes as listed. -/
def ProgramDecodes (program : Program) : Prop :=
  TableDecodes program.main ∧ ∀ helper ∈ program.helpers, TableDecodes helper.code

/-- The routine's own image is the first of the program's images. -/
theorem Program.mainMember (program : Program) (base : BitVec 32) :
    (⟨base, program.main⟩ : LinkedImage) ∈ program.images base :=
  List.mem_cons_self

/-! ## Stack ranges -/

/-- A nonwrapping range of physical bytes `[low, high)`. The stack pointer may
take any value in `[low, high]`. -/
structure StackRange where
  low : Nat
  high : Nat
  ordered : low ≤ high
  fits : high < 2 ^ 32

/-- The range of `bytes` bytes ending at `top`. When `bytes ≤ top.toNat`, it is
exactly `[top - bytes, top)`; the ABI layer requires that. -/
def StackRange.below (top : BitVec 32) (bytes : Nat) : StackRange :=
  ⟨top.toNat - bytes, top.toNat, Nat.sub_le _ _, top.isLt⟩

def StackRange.contains (range : StackRange) (address width : Nat) : Prop :=
  0 < width ∧ range.low ≤ address ∧ address + width ≤ range.high

def StackRange.spWithin (range : StackRange) (state : Machine) : Prop :=
  ∃ sp : BitVec 32, state.regs.get? Register.x2 = some sp ∧
    range.low ≤ sp.toNat ∧ sp.toNat ≤ range.high

def StackRange.subrange (child parent : StackRange) : Prop :=
  parent.low ≤ child.low ∧ child.high ≤ parent.high

theorem StackRange.containsParent {child parent : StackRange} (nested : child.subrange parent)
    {address width : Nat} (inside : child.contains address width) : parent.contains address width := by
  exact ⟨inside.1, Nat.le_trans nested.1 inside.2.1, Nat.le_trans inside.2.2 nested.2⟩

/-- An access starting below the range cannot be contained in it. -/
theorem StackRange.notContainsOfBelow {range : StackRange} {address width : Nat}
    (below : address < range.low) : ¬ range.contains address width :=
  fun inside => Nat.not_le_of_lt below inside.2.1

theorem StackRange.spWithinParent {child parent : StackRange} (nested : child.subrange parent)
    {state : Machine} (inside : child.spWithin state) : parent.spWithin state := by
  obtain ⟨sp, read, low, high⟩ := inside
  exact ⟨sp, read, Nat.le_trans nested.1 low, Nat.le_trans high nested.2⟩

/-- The stack pointer at the top of a range is within it. -/
theorem StackRange.spAtTop {top : BitVec 32} {bytes : Nat} {state : Machine}
    (sp : state.regs.get? Register.x2 = some top) : (StackRange.below top bytes).spWithin state :=
  ⟨top, sp, Nat.sub_le _ _, Nat.le_refl _⟩

/-- A smaller requirement gives a subrange of a larger one. -/
theorem StackRange.belowSubrange {top : BitVec 32} {small large : Nat} (le : small ≤ large) :
    (StackRange.below top small).subrange (StackRange.below top large) := by
  exact ⟨Nat.sub_le_sub_left le _, Nat.le_refl _⟩

/-- One PMA region permits the complete access for both reads and writes. -/
def ReadWriteMapped (machine : Machine) (address : BitVec 34) (width : Nat) : Prop :=
  ∃ regions region, Sail.readReg Register.pma_regions machine = .ok regions machine ∧
    matching_pma regions (.Physaddr address) width = some region ∧
    region.attributes.readable = true ∧ region.attributes.writable = true

/-- Each naturally aligned access of a supported width within the range is to
readable and writable memory. An empty range needs no memory mapping. -/
def StackAccessible (range : StackRange) (machine : Machine) : Prop :=
  ∀ (address : BitVec 32) (width : Nat), width ∈ [1, 2, 4] →
    address.toNat % width = 0 → range.contains address.toNat width →
    ReadWriteMapped machine (address.setWidth 34) width

/-! ## Access policies -/

/-- The data accesses a routine may make: `read address width` and
`write address width` for the effective address and width of each load and
store. A routine's statement defines its policy. -/
structure AccessPolicy where
  read : Nat → Nat → Prop
  write : Nat → Nat → Prop

def AccessPolicy.refines (small large : AccessPolicy) : Prop :=
  (∀ address width, small.read address width → large.read address width) ∧
  (∀ address width, small.write address width → large.write address width)

theorem AccessPolicy.refines_refl (policy : AccessPolicy) : policy.refines policy :=
  ⟨fun _ _ allowed => allowed, fun _ _ allowed => allowed⟩

/-- Memory outside every writable byte range keeps its contents, including absent bytes. -/
def MemoryFrame (policy : AccessPolicy) (start final : Machine) : Prop :=
  ∀ byte, (∀ address width, policy.write address width →
    address ≤ byte → byte < address + width → False) → final.mem[byte]? = start.mem[byte]?

/-- The modeled RV32IM instructions that retire without a data access. Loads
and stores have their own rules; every other Sail constructor is excluded. -/
def NoMemoryAccess : instruction → Bool
  | .UTYPE _ | .ITYPE _ | .RTYPE _ | .SHIFTIOP _ | .MUL _ | .DIV _ | .REM _
  | .BTYPE _ | .JAL _ | .JALR _ => true
  | _ => false

/-- The data access of one retired instruction. The footprint is checked even
when a store writes identical bytes or a later store restores them. The
memory facts record the Sail effect; the Sail step is required separately. -/
inductive StepAccess (policy : AccessPolicy) : instruction → Machine → Machine → Prop where
  | pure {operation state next} (known : NoMemoryAccess operation = true)
      (unchanged : next.mem = state.mem) : StepAccess policy operation state next
  | load {imm source destination isUnsigned width state next pointer}
      (pointerRead : read_xreg (regidx_to_fin source) state = .ok pointer state)
      (allowed : policy.read (pointer + imm.signExtend 32).toNat width)
      (unchanged : next.mem = state.mem) :
      StepAccess policy (.LOAD (imm, source, destination, isUnsigned, width)) state next
  | store {imm source destination width state next pointer}
      (pointerRead : read_xreg (regidx_to_fin destination) state = .ok pointer state)
      (allowed : policy.write (pointer + imm.signExtend 32).toNat width)
      (unchanged : ∀ byte, byte < (pointer + imm.signExtend 32).toNat ∨
        (pointer + imm.signExtend 32).toNat + width ≤ byte → next.mem[byte]? = state.mem[byte]?) :
      StepAccess policy (.STORE (imm, source, destination, width)) state next

theorem StepAccess.weaken {small large : AccessPolicy} (includes : small.refines large)
    {operation state next} (access : StepAccess small operation state next) :
    StepAccess large operation state next := by
  cases access with
  | pure known unchanged => exact .pure known unchanged
  | load read allowed unchanged => exact .load read (includes.1 _ _ allowed) unchanged
  | store read allowed unchanged => exact .store read (includes.2 _ _ allowed) unchanged

theorem StepAccess.frame {policy operation state next} (access : StepAccess policy operation state next) :
    MemoryFrame policy state next := by
  intro byte unwritten
  cases access with
  | pure _ unchanged | load _ _ unchanged => rw [unchanged]
  | store _ allowed unchanged =>
    apply unchanged
    by_contra! inside
    exact unwritten _ _ allowed inside.1 inside.2

/-! ## Traces -/

/-- Exact execution of listed instructions. Each retired step starts at a
listed address other than `stop`, fetches and decodes its listed word, and
makes only allowed data accesses. The stack pointer is within `range` in every
state, including the last. The policy governs the memory footprint and may
allow access to a delegated object outside a child stack range. -/
inductive LinkedTrace (images : List LinkedImage) (range : StackRange) (policy : AccessPolicy)
    (stop : BitVec 32) : Nat → Machine → Machine → Prop where
  | done (state : Machine) (sp : range.spWithin state) : LinkedTrace images range policy stop 0 state state
  | next {count : Nat} {state nextState final : Machine}
      (image : LinkedImage) (member : image ∈ images) (index : Fin image.code.length)
      (pc : state.regs.get? Register.PC = some (image.address index))
      (beforeStop : image.address index ≠ stop) (sp : range.spWithin state)
      (mode : MachineState state)
      (fetched : fetch () state = .ok (.F_Base image.code[index.val].1) state)
      (decoded : ext_decode image.code[index.val].1 state = .ok image.code[index.val].2 state)
      (retired : step state = some nextState)
      (access : StepAccess policy image.code[index.val].2 state nextState)
      (rest : LinkedTrace images range policy stop count nextState final) :
      LinkedTrace images range policy stop (count + 1) state final

namespace LinkedTrace

variable {images : List LinkedImage} {range : StackRange} {policy : AccessPolicy} {stop : BitVec 32}

theorem append {first second : Nat} {start middle final : Machine}
    (left : LinkedTrace images range policy stop first start middle)
    (right : LinkedTrace images range policy stop second middle final) :
    LinkedTrace images range policy stop (first + second) start final := by
  induction left with
  | done => simpa using right
  | next image member index pc before sp mode fetched decoded retired access _ previous =>
    rw [Nat.succ_add]
    exact .next image member index pc before sp mode fetched decoded retired access (previous right)

theorem runs {count : Nat} {start final : Machine}
    (trace : LinkedTrace images range policy stop count start final) :
    run count start = some final := by
  induction trace with
  | done => rfl
  | next _ _ _ _ _ _ _ _ _ retired _ _ previous => simp [run, retired, previous]

theorem frame {count : Nat} {start final : Machine}
    (trace : LinkedTrace images range policy stop count start final) :
    MemoryFrame policy start final := by
  intro address outside
  induction trace with
  | done => rfl
  | next _ _ _ _ _ _ _ _ _ _ access _ previous => exact previous.trans (access.frame address outside)

/-- The stack pointer is within the range in the final state. -/
theorem finalSp {count : Nat} {start final : Machine}
    (trace : LinkedTrace images range policy stop count start final) : range.spWithin final := by
  induction trace with
  | done _ sp => exact sp
  | next _ _ _ _ _ _ _ _ _ _ _ _ previous => exact previous

/-- The first retired instruction of a nonempty trace, with its data access. -/
theorem first {count : Nat} {start final : Machine}
    (trace : LinkedTrace images range policy stop (count + 1) start final) :
    ∃ image ∈ images, ∃ (index : Fin image.code.length) (nextState : Machine),
      start.regs.get? Register.PC = some (image.address index) ∧
      StepAccess policy image.code[index.val].2 start nextState := by
  cases trace with
  | next image member index pc _ _ _ _ _ _ access _ => exact ⟨image, member, index, _, pc, access⟩

theorem weaken {other : List LinkedImage} {outer : StackRange} {larger : AccessPolicy}
    {newStop : BitVec 32} {count : Nat} {start final : Machine}
    (trace : LinkedTrace images range policy stop count start final)
    (mapped : ∀ image ∈ images, image ∈ other)
    (nested : range.subrange outer) (allowed : policy.refines larger)
    (separate : ∀ image ∈ images, ∀ index, image.address index ≠ newStop) :
    LinkedTrace other outer larger newStop count start final := by
  induction trace with
  | done state sp => exact .done state (StackRange.spWithinParent nested sp)
  | next image member index pc _ sp mode fetched decoded retired access _ previous =>
    exact .next image (mapped image member) index pc (separate image member index)
      (StackRange.spWithinParent nested sp) mode fetched decoded retired (access.weaken allowed) previous

/-- Lift a single-image `LinkedTrace` into a multi-image program trace. -/
theorem weakenImage {image : LinkedImage} {images : List LinkedImage}
    {range : StackRange} {policy : AccessPolicy} {stop : BitVec 32}
    {steps : Nat} {first last : Machine}
    (trace : LinkedTrace [image] range policy stop steps first last)
    (member : image ∈ images)
    (separate : ∀ index, image.address index ≠ stop) :
    LinkedTrace images range policy stop steps first last :=
  trace.weaken (by simpa) ⟨Nat.le_refl _, Nat.le_refl _⟩ policy.refines_refl
    (by simpa using separate)

end LinkedTrace

/-- A 4-byte word survives a `MemoryFrame` whose write policy excludes all four
bytes. -/
theorem WordAt.afterMemoryFrame {policy : AccessPolicy} {first last : Machine}
    {address : Nat} {value : BitVec 32}
    (mem : MemoryFrame policy first last)
    (before : WordAt first.mem address value)
    (outside : ∀ writeAddress width, policy.write writeAddress width →
      ∀ byte : Fin 4, address + byte.val < writeAddress ∨ writeAddress + width ≤ address + byte.val) :
    WordAt last.mem address value := by
  intro byte
  rw [mem (address + byte.val) fun a w h le lt => by
    have := outside a w h byte
    omega]
  exact before byte

/-- `sync` preserves `IntegerRegistersPresent`. -/
theorem syncRegistersPresent {S : Type} [RegisterView S] (base : BitVec 32) (frame : Machine)
    (state : S) (present : IntegerRegistersPresent frame) :
    IntegerRegistersPresent (sync base frame state) := by
  intro index nonzero
  by_cases member : index ∈ tracked S
  · have read := syncRead (base := base) (frame := frame) state member
    obtain ⟨number, bound⟩ := index
    match number, bound, nonzero, read with
    | 0, _, nonzero, _ => exact absurd rfl nonzero
    | _ + 1, _, _, read => exact ⟨_, readXReg_succ.mp read⟩
  · have same : (sync base frame state).regs.get? (reg_of_fin index) =
        frame.regs.get? (reg_of_fin index) :=
      syncFrame state (reg_of_fin index) (regOfFinNePC index) reg_of_fin_neq_nextPC
        (fun other otherMem same => by
          have otherNz : other ≠ 0 := fun z => RegisterView.nonzero (Snapshot := S) (z ▸ otherMem)
          by_cases eq : other = index
          · exact member (eq ▸ otherMem)
          · exact regOfFinInjective otherNz nonzero eq same)
    rw [same]
    exact present index nonzero

end Riscfree.RV32
