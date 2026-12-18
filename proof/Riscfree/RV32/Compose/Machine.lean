import Riscfree.RV32.Invocation

/-!
# Shared machine readiness, memory attributes and loaded programs

Data-structure-independent machine-level facts for compositional verification
over the RV32 shared call contract:

* `PreparedRegisters`: the registers a caller may set when preparing a call
  (`sp` together with `CallClobbered`).
* `SamePma`: equality of `pma_regions`, which transports every accessibility
  predicate.
* `MachineReady`: the register invariants (`MachineState`, `misa.M = 1`,
  presence of callee-saved integer registers) preserved across calls and
  register preparation.
* `ImageWellFormed`, `RangesCovered`, `ProgramLoaded`,
  `KeepsPrograms`: loaded code and constant data and their preservation across
  any admissible call whose protected load ranges cover the target's.

Nothing in this module mentions any specific data structure.
-/

namespace Riscfree.RV32.Compose

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

/-! ## Prepared registers and memory attributes -/

/-- The registers a caller may overwrite when preparing a call: the stack
pointer together with the call-clobbered registers. Every callee-saved register
other than `sp`, and every CSR, lies outside this list. -/
def PreparedRegisters : List Register :=
  Register.x2 :: CallClobbered

/-- `second` has the memory-attribute configuration of `first`. -/
def SamePma (first second : Machine) : Prop :=
  second.regs.get? Register.pma_regions = first.regs.get? Register.pma_regions

theorem SamePma.refl (machine : Machine) : SamePma machine machine := rfl

theorem SamePma.symm {first second : Machine} (same : SamePma first second) :
    SamePma second first :=
  Eq.symm same

theorem SamePma.trans {first second third : Machine} (left : SamePma first second)
    (right : SamePma second third) : SamePma first third :=
  Eq.trans right left

theorem SamePma.ofFrame {first second : Machine} (frame : RegisterFrame first second) :
    SamePma first second :=
  frame Register.pma_regions (by decide)

theorem SamePma.ofPreparedKept {first second : Machine}
    (kept : ∀ register ∉ PreparedRegisters, second.regs.get? register = first.regs.get? register) :
    SamePma first second :=
  kept Register.pma_regions (by decide)

theorem SamePma.read {first second : Machine} (same : SamePma first second) {regions}
    (read : Sail.readReg Register.pma_regions first = .ok regions first) :
    Sail.readReg Register.pma_regions second = .ok regions second :=
  readReg_succ.mpr (Eq.trans same (readReg_succ.mp read))

/-! ## Memory accessibility preservation -/

theorem accessible_ofPma {range : ByteRange} {first second : Machine}
    (accessible : range.Accessible first) (same : SamePma first second) :
    range.Accessible second := by
  intro address width widths aligned inside
  obtain ⟨regions, region, read, rest⟩ := accessible address width widths aligned inside
  exact ⟨regions, region, same.read read, rest⟩

theorem stackAccessible_ofPma {range : StackRange} {first second : Machine}
    (accessible : StackAccessible range first) (same : SamePma first second) :
    StackAccessible range second := by
  intro address width widths aligned inside
  obtain ⟨regions, region, read, rest⟩ := accessible address width widths aligned inside
  exact ⟨regions, region, same.read read, rest⟩

/-! ## Machine readiness -/

/-- A register outside the integer file and the program counters is not
call-clobbered. -/
theorem notClobbered {key : Register} (notX : ∀ index : Fin 32, reg_of_fin index ≠ key)
    (notPC : key ≠ Register.PC) (notNext : key ≠ Register.nextPC) : key ∉ CallClobbered := by
  intro member
  simp only [CallClobbered, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact notPC h
  · exact notNext h
  all_goals subst h
  · exact notX 1 rfl
  · exact notX 5 rfl
  · exact notX 6 rfl
  · exact notX 7 rfl
  · exact notX 10 rfl
  · exact notX 11 rfl
  · exact notX 12 rfl
  · exact notX 13 rfl
  · exact notX 14 rfl
  · exact notX 15 rfl
  · exact notX 16 rfl
  · exact notX 17 rfl
  · exact notX 28 rfl
  · exact notX 29 rfl
  · exact notX 30 rfl
  · exact notX 31 rfl

/-- The register invariants of a call entry that survive every call's
`RegisterFrame`: machine mode, `misa.M = 1`, and the presence of every
callee-saved integer register. -/
structure MachineReady (machine : Machine) : Prop where
  state : MachineState machine
  multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1
  present : ∀ index : Fin 32, index ≠ 0 → reg_of_fin index ∉ CallClobbered →
    ∃ value, machine.regs.get? (reg_of_fin index) = some value

theorem MachineReady.ofEntry {image : ExecutableImage} {resume sp : BitVec 32} {stackBytes : Nat}
    {regions : List CallerRegion} {machine : Machine}
    (entry : MachineEntry image resume sp stackBytes regions machine) : MachineReady machine :=
  ⟨entry.call.mode.toMachineState, entry.multiply,
    fun index nonzero _ => entry.call.registers index nonzero⟩

theorem MachineReady.ofAdmissible {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image : ExecutableImage} {stackBytes : Nat} {args : Arguments} {input : Input}
    {resume sp : BitVec 32} {machine : Machine}
    (admissible : Admissible behavior image stackBytes args input resume sp machine) :
    MachineReady machine :=
  MachineReady.ofEntry admissible.2.2

theorem MachineReady.ofKept {first second : Machine} (ready : MachineReady first)
    (kept : ∀ register ∉ CallClobbered, second.regs.get? register = first.regs.get? register) :
    MachineReady second := by
  refine ⟨ready.state.transfer fun key notX notPC notNext => kept key (notClobbered notX notPC notNext),
    ?_, fun index nonzero safe => ?_⟩
  · obtain ⟨misa, read, bit⟩ := ready.multiply
    exact ⟨misa, readReg_succ.mpr ((kept Register.misa (by decide)).trans (readReg_succ.mp read)), bit⟩
  · rw [kept _ safe]
    exact ready.present index nonzero safe

theorem MachineReady.ofFrame {first second : Machine} (ready : MachineReady first)
    (frame : RegisterFrame first second) : MachineReady second :=
  ready.ofKept frame

theorem MachineReady.ofPreparedKept {first second : Machine} (ready : MachineReady first)
    (kept : ∀ register ∉ PreparedRegisters, second.regs.get? register = first.regs.get? register)
    (spPresent : ∃ sp, second.regs.get? Register.x2 = some sp) : MachineReady second := by
  have notPrep : ∀ {key : Register}, key ≠ Register.x2 → key ∉ CallClobbered →
      key ∉ PreparedRegisters := by
    intro key neSp notClob mem
    simp only [PreparedRegisters, List.mem_cons] at mem
    rcases mem with rfl | h
    · exact neSp rfl
    · exact notClob h
  refine ⟨ready.state.transfer fun key notX notPC notNext =>
      kept key (notPrep (fun h => notX 2 h.symm) (notClobbered notX notPC notNext)),
    ?_, fun index nonzero safe => ?_⟩
  · obtain ⟨misa, read, bit⟩ := ready.multiply
    exact ⟨misa, readReg_succ.mpr ((kept Register.misa (by decide)).trans (readReg_succ.mp read)), bit⟩
  · by_cases isSp : reg_of_fin index = Register.x2
    · rw [isSp]; exact spPresent
    · rw [kept _ (notPrep isSp safe)]
      exact ready.present index nonzero safe

/-! ## Protected ranges and loaded programs -/

/-- Every byte covered by a range in `sub` is covered by some range in `sup`. -/
def RangesCovered (sub sup : List ByteRange) : Prop :=
  ∀ byte, (∃ r ∈ sub, r.contains byte 1) → ∃ r ∈ sup, r.contains byte 1

theorem RangesCovered.refl (ranges : List ByteRange) : RangesCovered ranges ranges :=
  fun _ h => h

theorem RangesCovered.trans {a b c : List ByteRange}
    (left : RangesCovered a b) (right : RangesCovered b c) : RangesCovered a c :=
  fun byte h => right byte (left byte h)

theorem RangesCovered.ofEq {a b : List ByteRange} (eq : a = b) : RangesCovered a b :=
  eq ▸ RangesCovered.refl a

/-- An executable image whose code images are pairwise disjoint and whose text
and constant data lie within its protected load ranges. -/
structure ImageWellFormed (image : ExecutableImage) : Prop where
  disjoint : image.program.Disjoint image.entry
  textReserved : ∀ address, image.program.text image.entry address →
    ∃ reserved ∈ image.reserved, reserved.contains address 1
  constantsReserved : ∀ data ∈ image.constants, ∀ address, data.range.contains address 1 →
    ∃ reserved ∈ image.reserved, reserved.contains address 1

/-- An image without constants is well formed if each piece of its text lies in
one load range, which can be decided. -/
theorem ImageWellFormed.ofChecks {image : ExecutableImage} (disjoint : image.program.Disjoint image.entry)
    (inside : ∀ linked ∈ image.program.images image.entry, ∃ reserved ∈ image.reserved,
      reserved.start ≤ linked.base.toNat ∧
        linked.base.toNat + 4 * linked.code.length ≤ reserved.start + reserved.size)
    (constants : image.constants = none) : ImageWellFormed image where
  disjoint := disjoint
  textReserved := by
    rintro address ⟨linked, member, low, high⟩
    obtain ⟨reserved, covered, start, size⟩ := inside linked member
    have low : linked.base.toNat ≤ address := low
    have high : address < linked.base.toNat + 4 * linked.code.length := high
    exact ⟨reserved, covered, Nat.one_pos, by omega, by omega⟩
  constantsReserved := by
    intro data member
    rw [constants] at member
    cases member

/-- Both the program text and any constant data of `image` are loaded in `machine`. -/
def ProgramLoaded (image : ExecutableImage) (machine : Machine) : Prop :=
  (∀ linked ∈ image.program.images image.entry, linked.loaded machine) ∧
  (∀ data ∈ image.constants, data.Loaded machine)

theorem ProgramLoaded.ofEntry {image : ExecutableImage} {resume sp : BitVec 32} {stackBytes : Nat}
    {regions : List CallerRegion} {machine : Machine}
    (entry : MachineEntry image resume sp stackBytes regions machine) :
    ProgramLoaded image machine :=
  ⟨entry.call.loaded, entry.constantsLoaded⟩

theorem ProgramLoaded.ofAdmissible {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image : ExecutableImage} {stackBytes : Nat} {args : Arguments} {input : Input}
    {resume sp : BitVec 32} {machine : Machine}
    (admissible : Admissible behavior image stackBytes args input resume sp machine) :
    ProgramLoaded image machine :=
  ProgramLoaded.ofEntry admissible.2.2

/-- A loaded well-formed image stays loaded when memory attributes are
unchanged and no byte of its protected load ranges changes. -/
theorem ProgramLoaded.transfer {image : ExecutableImage} {first second : Machine}
    (wellFormed : ImageWellFormed image) (loaded : ProgramLoaded image first)
    (same : SamePma first second)
    (kept : ∀ byte, (∃ reserved ∈ image.reserved, reserved.contains byte 1) →
      second.mem[byte]? = first.mem[byte]?) :
    ProgramLoaded image second := by
  refine ⟨fun linked member => ?_, fun data member => ?_⟩
  · have code := loaded.1 linked member
    have moved := code.withMemory second.mem fun byte low high =>
      kept byte (wellFormed.textReserved byte ⟨linked, member, low, high⟩)
    exact moved.transfer same rfl
  · have constant := loaded.2 data member
    refine ⟨constant.fits, fun index value selected => ?_, fun address width widths aligned inside => ?_⟩
    · have bound : index < data.bytes.length := by
        rcases List.getElem?_eq_some_iff.mp selected with ⟨bound, _⟩
        exact bound
      rw [kept _ (wellFormed.constantsReserved data member _ ⟨Nat.one_pos, by simp [ConstantData.range],
        by simp [ConstantData.range]; omega⟩)]
      exact constant.bytes index value selected
    · obtain ⟨regions, region, read, rest⟩ := constant.readable address width widths aligned inside
      exact ⟨regions, region, same.read read, rest⟩

/-- Every listed image that was loaded in `first` remains loaded in `second`. -/
def KeepsPrograms (images : List ExecutableImage) (first second : Machine) : Prop :=
  ∀ image ∈ images, ProgramLoaded image first → ProgramLoaded image second

theorem KeepsPrograms.refl (images : List ExecutableImage) (machine : Machine) :
    KeepsPrograms images machine machine :=
  fun _ _ loaded => loaded

theorem KeepsPrograms.trans {images : List ExecutableImage} {first second third : Machine}
    (left : KeepsPrograms images first second) (right : KeepsPrograms images second third) :
    KeepsPrograms images first third :=
  fun image member loaded => right image member (left image member loaded)

end Riscfree.RV32.Compose
