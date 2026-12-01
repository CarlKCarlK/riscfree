import Riscfree.RV32.Fetch

/-!
# Execution up to the first return

Every retired instruction starts at a listed instruction address, fetches its
listed word, confines writes to the callee's stack, and reads data only from
that stack or from bytes the routine's specification declares readable. After
every step, the stack pointer lies between the entry stack pointer minus the
stack requirement and the entry stack pointer, inclusive, so the requirement
also bounds how deep the stack pointer goes, not only the bytes accessed.
Instruction fetches are governed separately, by the listed addresses. Machine
mode with MPRV clear at each step makes each footprint a physical byte range. The
return address lies outside the image, so the trace cannot retire an
instruction at the caller and then return there a second time.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

abbrev Code := List (BitVec 32 × instruction)

/-- All register slots provided by an RV32 hart. Register zero is hardwired. -/
def IntegerRegistersPresent (machine : Machine) : Prop :=
  ∀ index : Fin 32, index ≠ 0 → ∃ value, machine.regs.get? (reg_of_fin index) = some value

/-- Registers permitted to change in a call under the RISC-V integer ABI. -/
def CallClobbered : List Register :=
  [.PC, .nextPC, .x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
   .x17, .x28, .x29, .x30, .x31]

/-- The return address is outside the entire byte range of the code image. -/
def OutsideCode (code : Code) (base address : BitVec 32) : Prop :=
  address.toNat < base.toNat ∨ base.toNat + 4 * code.length ≤ address.toNat

/-- A byte range in the nonwrapping interval below the entry stack pointer. -/
def StackContains (stackPointer : BitVec 32) (stackBytes address width : Nat) : Prop :=
  stackPointer.toNat - stackBytes ≤ address ∧ address + width ≤ stackPointer.toNat

/-- Bytes outside a writable region keep their contents, including absent bytes. -/
def StackFrame (stackPointer : BitVec 32) (stackBytes : Nat) (start final : Machine) : Prop :=
  ∀ address, ¬ StackContains stackPointer stackBytes address 1 →
    final.mem[address]? = start.mem[address]?

/-- Each naturally aligned stack access of a supported store width is writable.
The empty stack needs no memory mapping. -/
def WritableStack (stackPointer : BitVec 32) (stackBytes : Nat) (machine : Machine) : Prop :=
  ∀ (address : BitVec 32) (width : Nat), width ∈ [1, 2, 4] →
    address.toNat % width = 0 → StackContains stackPointer stackBytes address.toNat width →
    ∃ regions region, Sail.readReg Register.pma_regions machine = .ok regions machine ∧
      matching_pma regions (.Physaddr (address.setWidth 34)) width = some region ∧
      region.attributes.writable = true

/-- Entry to a leaf call under the RV32 integer ABI, with a private stack region. -/
structure CallEntry (code : Code) (base returnAddress stackPointer : BitVec 32)
    (stackBytes : Nat) (machine : Machine) : Prop where
  pc : machine.regs.get? Register.PC = some base
  nextPC : machine.regs.get? Register.nextPC = some base
  mode : MachineMode machine returnAddress
  registers : IntegerRegistersPresent machine
  image : CodeImage code base machine
  returnOutside : OutsideCode code base returnAddress
  sp : machine.regs.get? Register.x2 = some stackPointer
  stackAligned : stackPointer.toNat % 16 = 0
  stackFits : stackBytes ≤ stackPointer.toNat
  stackWritable : WritableStack stackPointer stackBytes machine
  codeOutsideStack : ∀ address, base.toNat ≤ address → address < base.toNat + 4 * code.length →
    ¬ StackContains stackPointer stackBytes address 1

/-- The stack pointer lies within the stack requirement below its entry value,
inclusive at both ends. With the requirement at most the entry value
(`CallEntry.stackFits`), the range does not wrap. -/
def StackDepth (stackPointer : BitVec 32) (stackBytes : Nat) (machine : Machine) : Prop :=
  ∃ current : BitVec 32, machine.regs.get? Register.x2 = some current ∧
    stackPointer.toNat - stackBytes ≤ current.toNat ∧ current.toNat ≤ stackPointer.toNat

/-- The stack pointer at its entry value satisfies every depth bound. -/
theorem StackDepth.atEntry {stackPointer : BitVec 32} {stackBytes : Nat} {machine : Machine}
    (sp : machine.regs.get? Register.x2 = some stackPointer) :
    StackDepth stackPointer stackBytes machine :=
  ⟨stackPointer, sp, Nat.sub_le _ _, Nat.le_refl _⟩

/-- The bytes, besides its stack, that a routine may read as data. Each
routine's specification names them; for `popcount128`, the four input words.
Reading the code image as data needs it listed here too. -/
abbrev Readable := Nat → Prop

/-- The modeled RV32IM instructions that can retire without a data access.
Loads and stores are handled by their own rules; every other Sail constructor
is excluded. -/
def NoMemoryAccess : instruction → Bool
  | .UTYPE _ | .ITYPE _ | .RTYPE _ | .SHIFTIOP _ | .MUL _ | .DIV _ | .REM _
  | .BTYPE _ | .JAL _ | .JALR _ => true
  | _ => false

/-- Every byte of a load footprint is on the stack or declared readable. -/
def ReadAllowed (stackPointer : BitVec 32) (stackBytes : Nat) (readable : Readable)
    (address width : Nat) : Prop :=
  ∀ byte, address ≤ byte → byte < address + width →
    StackContains stackPointer stackBytes byte 1 ∨ readable byte

/-- The data access of one retired instruction. An instruction with no access
leaves memory unchanged. A load's whole footprint is on the stack or declared
readable, and it leaves memory unchanged. A store's whole footprint is on the
stack, checked even when its bytes already hold the values being stored or a
later store restores them. The memory facts record the Sail effect. -/
inductive StepAccess (stackPointer : BitVec 32) (stackBytes : Nat) (readable : Readable) :
    instruction → Machine → Machine → Prop where
  | none {operation state nextState} (known : NoMemoryAccess operation = true)
      (unchanged : nextState.mem = state.mem) :
      StepAccess stackPointer stackBytes readable operation state nextState
  | load {imm address destination isUnsigned width state nextState pointer}
      (size : width ∈ [1, 2, 4])
      (read : read_xreg (regidx_to_fin address) state = .ok pointer state)
      (allowed : ReadAllowed stackPointer stackBytes readable
        (pointer + imm.signExtend 32).toNat width)
      (unchanged : nextState.mem = state.mem) :
      StepAccess stackPointer stackBytes readable
        (.LOAD (imm, address, destination, isUnsigned, width)) state nextState
  | store {imm source address width state nextState pointer}
      (size : width ∈ [1, 2, 4])
      (read : read_xreg (regidx_to_fin address) state = .ok pointer state)
      (inside : StackContains stackPointer stackBytes (pointer + imm.signExtend 32).toNat width)
      (unchanged : ∀ byte, byte < (pointer + imm.signExtend 32).toNat ∨
        (pointer + imm.signExtend 32).toNat + width ≤ byte →
          nextState.mem[byte]? = state.mem[byte]?) :
      StepAccess stackPointer stackBytes readable (.STORE (imm, source, address, width)) state nextState

theorem StepAccess.frame {stackPointer stackBytes readable operation state nextState}
    (access : StepAccess stackPointer stackBytes readable operation state nextState) :
    StackFrame stackPointer stackBytes state nextState := by
  intro byte outside
  cases access with
  | none _ unchanged => rw [unchanged]
  | load _ _ _ unchanged => rw [unchanged]
  | store _ _ inside unchanged =>
    unfold StackContains at inside outside
    exact unchanged byte (by omega)

/-- A finite execution entirely within one verified code image. -/
inductive CodeTrace (code : Code) (base stackPointer : BitVec 32) (stackBytes : Nat)
    (readable : Readable) : Nat → Machine → Machine → Prop where
  | done (state : Machine) : CodeTrace code base stackPointer stackBytes readable 0 state state
  | next {count : Nat} {state nextState final : Machine} (index : Fin code.length)
      (pc : state.regs.get? Register.PC = some (base + BitVec.ofNat 32 (index.val * 4)))
      (mode : MachineState state)
      (fetched : fetch () state = .ok (.F_Base code[index.val].1) state)
      (decoded : ext_decode code[index.val].1 state = .ok code[index.val].2 state)
      (retired : step state = some nextState)
      (access : StepAccess stackPointer stackBytes readable code[index.val].2 state nextState)
      (depth : StackDepth stackPointer stackBytes nextState)
      (rest : CodeTrace code base stackPointer stackBytes readable count nextState final) :
      CodeTrace code base stackPointer stackBytes readable (count + 1) state final

theorem CodeTrace.append {code : Code} {base stackPointer : BitVec 32}
    {stackBytes firstCount secondCount : Nat} {readable : Readable} {start middle final : Machine}
    (first : CodeTrace code base stackPointer stackBytes readable firstCount start middle)
    (second : CodeTrace code base stackPointer stackBytes readable secondCount middle final) :
    CodeTrace code base stackPointer stackBytes readable (firstCount + secondCount) start final := by
  induction first with
  | done => simpa using second
  | next index pc mode fetched decoded retired access depth _ previous =>
    rw [Nat.succ_add]
    exact .next index pc mode fetched decoded retired access depth (previous second)

theorem CodeTrace.runs {code : Code} {base stackPointer : BitVec 32} {stackBytes count : Nat}
    {readable : Readable} {start final : Machine}
    (trace : CodeTrace code base stackPointer stackBytes readable count start final) :
    run count start = some final := by
  induction trace with
  | done => rfl
  | next _ _ _ _ _ retired _ _ _ previous => simp [run, retired, previous]

theorem CodeTrace.frame {code base stackPointer stackBytes readable count start final}
    (trace : CodeTrace code base stackPointer stackBytes readable count start final) :
    StackFrame stackPointer stackBytes start final := by
  intro address outside
  induction trace with
  | done => rfl
  | next _ _ _ _ _ _ access _ _ previous => exact previous.trans (access.frame address outside)

/-- The first retired instruction of a nonempty trace: the one listed at the
starting PC, with its data access. -/
theorem CodeTrace.first {code base stackPointer stackBytes readable count start final}
    (trace : CodeTrace code base stackPointer stackBytes readable (count + 1) start final) :
    ∃ (index : Fin code.length) (nextState : Machine),
      start.regs.get? Register.PC = some (base + BitVec.ofNat 32 (index.val * 4)) ∧
      StepAccess stackPointer stackBytes readable code[index.val].2 start nextState := by
  cases trace with
  | next index pc _ _ _ _ access _ _ => exact ⟨index, _, pc, access⟩

/-- Every state a trace reaches, including its final state, satisfies the
depth bound, given that its starting state does. -/
theorem CodeTrace.finalDepth {code base stackPointer stackBytes readable count start final}
    (trace : CodeTrace code base stackPointer stackBytes readable count start final)
    (initial : StackDepth stackPointer stackBytes start) :
    StackDepth stackPointer stackBytes final := by
  induction trace with
  | done => exact initial
  | next _ _ _ _ _ _ _ depth _ previous => exact previous depth

/-- A nonempty trace ending at the caller, with the PC committed. -/
def FirstReturn (code : Code) (base returnAddress stackPointer : BitVec 32) (stackBytes : Nat)
    (readable : Readable) (count : Nat) (start final : Machine) : Prop :=
  0 < count ∧ CodeTrace code base stackPointer stackBytes readable count start final ∧
    base.toNat + 4 * code.length ≤ 2 ^ 32 ∧ OutsideCode code base returnAddress ∧
    final.regs.get? Register.PC = some returnAddress ∧
    final.regs.get? Register.nextPC = some returnAddress

/-- Every table entry decodes as listed, including entries no verified call reaches. -/
def TableDecodes (code : Code) : Prop :=
  ∀ (state : Machine)
    (_ : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (_ : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (_ : Sail.readReg Register.misa state = .ok misa state)
    (_ : _get_Misa_M misa = 1#1),
    ∀ entry ∈ code, ext_decode entry.1 state = .ok entry.2 state

end Riscfree.RV32
