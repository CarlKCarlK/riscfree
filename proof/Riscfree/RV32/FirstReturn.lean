import Riscfree.RV32.Fetch

/-!
# Execution up to the first return

Every retired instruction starts at a listed instruction address, fetches its
listed word, and confines writes to the callee's stack. Machine mode with
MPRV clear at each step makes the footprint a physical byte range. The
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

/-- The modeled RV32IM instructions that can retire without a memory write.
Other Sail constructors are excluded unless explicitly handled as stores. -/
def NoMemoryWrite : instruction → Bool
  | .UTYPE _ | .ITYPE _ | .RTYPE _ | .SHIFTIOP _ | .MUL _ | .DIV _ | .REM _
  | .LOAD _ | .BTYPE _ | .JAL _ | .JALR _ => true
  | _ => false

/-- A retired instruction has no write, or its entire store footprint is in
the stack. The footprint is checked even when its bytes already hold the
values being stored. The accompanying memory equality records the Sail effect. -/
inductive StepWrites (stackPointer : BitVec 32) (stackBytes : Nat) :
    instruction → Machine → Machine → Prop where
  | none {operation state nextState} (known : NoMemoryWrite operation = true)
      (unchanged : nextState.mem = state.mem) : StepWrites stackPointer stackBytes operation state nextState
  | store {imm source address width state nextState pointer}
      (size : width ∈ [1, 2, 4])
      (read : read_xreg (regidx_to_fin address) state = .ok pointer state)
      (inside : StackContains stackPointer stackBytes (pointer + imm.signExtend 32).toNat width)
      (unchanged : ∀ byte, byte < (pointer + imm.signExtend 32).toNat ∨
        (pointer + imm.signExtend 32).toNat + width ≤ byte →
          nextState.mem[byte]? = state.mem[byte]?) :
      StepWrites stackPointer stackBytes (.STORE (imm, source, address, width)) state nextState

theorem StepWrites.frame {stackPointer stackBytes operation state nextState}
    (writes : StepWrites stackPointer stackBytes operation state nextState) :
    StackFrame stackPointer stackBytes state nextState := by
  intro byte outside
  cases writes with
  | none _ unchanged => rw [unchanged]
  | store _ _ inside unchanged =>
    unfold StackContains at inside outside
    exact unchanged byte (by omega)

/-- A finite execution entirely within one verified code image. -/
inductive CodeTrace (code : Code) (base stackPointer : BitVec 32) (stackBytes : Nat) :
    Nat → Machine → Machine → Prop where
  | done (state : Machine) : CodeTrace code base stackPointer stackBytes 0 state state
  | next {count : Nat} {state nextState final : Machine} (index : Fin code.length)
      (pc : state.regs.get? Register.PC = some (base + BitVec.ofNat 32 (index.val * 4)))
      (mode : MachineState state)
      (fetched : fetch () state = .ok (.F_Base code[index.val].1) state)
      (decoded : ext_decode code[index.val].1 state = .ok code[index.val].2 state)
      (retired : step state = some nextState)
      (writes : StepWrites stackPointer stackBytes code[index.val].2 state nextState)
      (rest : CodeTrace code base stackPointer stackBytes count nextState final) :
      CodeTrace code base stackPointer stackBytes (count + 1) state final

theorem CodeTrace.append {code : Code} {base stackPointer : BitVec 32}
    {stackBytes firstCount secondCount : Nat} {start middle final : Machine}
    (first : CodeTrace code base stackPointer stackBytes firstCount start middle)
    (second : CodeTrace code base stackPointer stackBytes secondCount middle final) :
    CodeTrace code base stackPointer stackBytes (firstCount + secondCount) start final := by
  induction first with
  | done => simpa using second
  | next index pc mode fetched decoded retired writes _ previous =>
    rw [Nat.succ_add]
    exact .next index pc mode fetched decoded retired writes (previous second)

theorem CodeTrace.runs {code : Code} {base stackPointer : BitVec 32} {stackBytes count : Nat}
    {start final : Machine} (trace : CodeTrace code base stackPointer stackBytes count start final) :
    run count start = some final := by
  induction trace with
  | done => rfl
  | next _ _ _ _ _ retired _ _ previous => simp [run, retired, previous]

theorem CodeTrace.frame {code base stackPointer stackBytes count start final}
    (trace : CodeTrace code base stackPointer stackBytes count start final) :
    StackFrame stackPointer stackBytes start final := by
  intro address outside
  induction trace with
  | done => rfl
  | next _ _ _ _ _ _ writes _ previous => exact previous.trans (writes.frame address outside)

/-- A nonempty trace ending at the caller, with the PC committed. -/
def FirstReturn (code : Code) (base returnAddress stackPointer : BitVec 32) (stackBytes count : Nat)
    (start final : Machine) : Prop :=
  0 < count ∧ CodeTrace code base stackPointer stackBytes count start final ∧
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
