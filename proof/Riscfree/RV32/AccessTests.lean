import Riscfree.RV32.StackBudget
import Riscfree.RV32.Decode

/-!
# Regression tests for the per-step access rules

Each test is a small routine and a kernel-checked theorem about every trace of
it. Which memory a routine may use is its statement's choice, so the tests use
an example policy of the kind `popcount128` approves: stores only on the stack,
loads from the stack or declared readable bytes. The machine layer itself
allows any policy, including delegated caller-owned buffers (last section).

The negative tests show that no `LinkedTrace` can start with an access the
policy forbids, whatever the machine holds: a store to a global outside the
stack, including a store of the value the global already holds and a store
that a later instruction would undo, and a load from memory that is neither
stack nor declared readable, including the routine's own code bytes. The
stack-pointer tests show that the range bounds `sp` in every state, even when
no memory is touched. Whole-routine positive tests are the routine proofs.

The instruction words are the real RV32 encodings of the listed assembly.
-/

namespace Riscfree.RV32.AccessTests

open LeanRV32D LeanRV32D.Functions RV32IM

/-- An example routine policy: stores only within the stack range, loads only
from bytes that are on the stack or declared readable. -/
def stackOnly (range : StackRange) (readable : Nat → Prop) : AccessPolicy :=
  ⟨fun address width => ∀ byte, address ≤ byte → byte < address + width →
      range.contains byte 1 ∨ readable byte,
    fun address width => range.contains address width⟩

/-! ## Test routines -/

def ret : BitVec 32 × instruction := (0x00008067, .JALR (0, reg 1, reg 0))

/-- `sw t0, 0(a1)`, then return: a store through a pointer argument. -/
def storeGlobal : Code := [(0x0055a023, .STORE (0, reg 5, reg 11, 4)), ret]

/-- `sw zero, 0(a1); sw t0, 0(a1)`, then return: with `t0` holding the old
value, the second store undoes the first, leaving memory unchanged. -/
def storeThenRestore : Code :=
  [(0x0005a023, .STORE (0, reg 0, reg 11, 4)), (0x0055a023, .STORE (0, reg 5, reg 11, 4)), ret]

/-- `lw t0, 0(a1)`, then return: a load through a pointer argument. -/
def loadGlobal : Code := [(0x0005a283, .LOAD (0, reg 11, reg 5, false, 4)), ret]

/-! ## The first step of a short trace -/

/-- In a single image of at most four instructions, a trace that starts at its
base starts with the first listed instruction. -/
theorem firstAtBase {code : Code} {base stop : BitVec 32} {range : StackRange}
    {policy : AccessPolicy} {count : Nat} {start final : Machine} (short : code.length ≤ 4)
    (atBase : start.regs.get? Register.PC = some base)
    (trace : LinkedTrace [⟨base, code⟩] range policy stop (count + 1) start final) :
    ∃ (nonempty : 0 < code.length) (nextState : Machine),
      StepAccess policy code[0].2 start nextState := by
  obtain ⟨image, member, index, nextState, pc, access⟩ := trace.first
  simp only [List.mem_singleton] at member
  subst member
  rw [atBase] at pc
  -- The image is a structure literal; restate its fields' facts directly.
  have bound : index.val < code.length := index.isLt
  have same : base.toNat = (base + BitVec.ofNat 32 (index.val * 4)).toNat :=
    congrArg BitVec.toNat (Option.some.inj pc)
  have small : index.val * 4 < 2 ^ 32 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at same
  have zero : index.val = 0 := by have := base.isLt; omega
  have nonempty : 0 < code.length := by omega
  refine ⟨nonempty, nextState, ?_⟩
  have : index = ⟨0, nonempty⟩ := Fin.ext zero
  subst this
  exact access

/-- A store retires only with its footprint allowed by the policy. -/
theorem storeAllowed {policy : AccessPolicy} {imm : BitVec 12} {source destination : regidx}
    {width : Nat} {state nextState : Machine} {pointer : BitVec 32}
    (access : StepAccess policy (.STORE (imm, source, destination, (width : Int))) state nextState)
    (read : read_xreg (regidx_to_fin destination) state = .ok pointer state) :
    policy.write (pointer + imm.signExtend 32).toNat width := by
  cases access with
  | pure known => simp [NoMemoryAccess] at known
  | store stored allowed _ =>
    rw [read] at stored
    cases stored
    simpa using allowed

/-- A load retires only with its footprint allowed by the policy. -/
theorem loadAllowed {policy : AccessPolicy} {imm : BitVec 12} {source destination : regidx}
    {isUnsigned : Bool} {width : Nat} {state nextState : Machine} {pointer : BitVec 32}
    (access : StepAccess policy (.LOAD (imm, source, destination, isUnsigned, (width : Int)))
      state nextState)
    (read : read_xreg (regidx_to_fin source) state = .ok pointer state) :
    policy.read (pointer + imm.signExtend 32).toNat width := by
  cases access with
  | pure known => simp [NoMemoryAccess] at known
  | load loaded allowed _ =>
    rw [read] at loaded
    cases loaded
    simpa using allowed

/-! ## Negative tests: unauthorized writes -/

/-- A store to a global outside the stack cannot retire, whatever the global
already holds: a volatile store of the value already there is rejected too. -/
theorem storeGlobalRejected {base stop global : BitVec 32} {range : StackRange}
    {readable : Nat → Prop} {count : Nat} {start final : Machine}
    (atBase : start.regs.get? Register.PC = some base)
    (pointer : read_xreg (regidx_to_fin (reg 11)) start = .ok global start)
    (outside : ¬ range.contains global.toNat 4) :
    ¬ LinkedTrace [⟨base, storeGlobal⟩] range (stackOnly range readable) stop (count + 1) start final := by
  intro trace
  obtain ⟨_, _, access⟩ := firstAtBase (by decide) atBase trace
  have inside := storeAllowed access pointer
  simp only [stackOnly, BitVec.signExtend, BitVec.toNat_add] at inside
  exact outside (by simpa [Nat.mod_eq_of_lt global.isLt] using inside)

/-- A store that a later store undoes is rejected at the first store, even
though memory would end unchanged. -/
theorem storeThenRestoreRejected {base stop global : BitVec 32} {range : StackRange}
    {readable : Nat → Prop} {count : Nat} {start final : Machine}
    (atBase : start.regs.get? Register.PC = some base)
    (pointer : read_xreg (regidx_to_fin (reg 11)) start = .ok global start)
    (outside : ¬ range.contains global.toNat 4) :
    ¬ LinkedTrace [⟨base, storeThenRestore⟩] range (stackOnly range readable) stop (count + 1)
      start final := by
  intro trace
  obtain ⟨_, _, access⟩ := firstAtBase (by decide) atBase trace
  have inside := storeAllowed access pointer
  simp only [stackOnly, BitVec.signExtend, BitVec.toNat_add] at inside
  exact outside (by simpa [Nat.mod_eq_of_lt global.isLt] using inside)

/-! ## Negative tests: unauthorized reads -/

/-- A load from memory that is neither stack nor declared readable cannot
retire. This covers a device register whose read has side effects. -/
theorem loadGlobalRejected {base stop global : BitVec 32} {range : StackRange}
    {readable : Nat → Prop} {count : Nat} {start final : Machine}
    (atBase : start.regs.get? Register.PC = some base)
    (pointer : read_xreg (regidx_to_fin (reg 11)) start = .ok global start)
    (forbidden : ¬ range.contains global.toNat 1 ∧ ¬ readable global.toNat) :
    ¬ LinkedTrace [⟨base, loadGlobal⟩] range (stackOnly range readable) stop (count + 1) start final := by
  intro trace
  obtain ⟨_, _, access⟩ := firstAtBase (by decide) atBase trace
  have allowed := loadAllowed access pointer
  simp only [stackOnly] at allowed
  have first := allowed global.toNat (by simp) (by simp)
  rcases first with inStack | isReadable
  · exact forbidden.1 inStack
  · exact forbidden.2 isReadable

/-- Instruction fetches do not make code readable as data: a routine that
loads its own first instruction word is rejected unless its policy declares
those bytes readable. -/
theorem loadOwnCodeRejected {base stop : BitVec 32} {range : StackRange}
    {readable : Nat → Prop} {count : Nat} {start final : Machine}
    (atBase : start.regs.get? Register.PC = some base)
    (pointer : read_xreg (regidx_to_fin (reg 11)) start = .ok base start)
    (codeNotStack : ¬ range.contains base.toNat 1) (codeNotData : ¬ readable base.toNat) :
    ¬ LinkedTrace [⟨base, loadGlobal⟩] range (stackOnly range readable) stop (count + 1) start final :=
  loadGlobalRejected atBase pointer ⟨codeNotStack, codeNotData⟩

/-! ## Positive tests: legitimate accesses -/

/-- A routine's own frame slots are on its stack: with a 64-byte range, the
word at `sp - 4` and the 48 bytes below `sp` are inside. -/
theorem frameSlotsInside (stackPointer : BitVec 32) (fits : 64 ≤ stackPointer.toNat) :
    (StackRange.below stackPointer 64).contains (stackPointer.toNat - 4) 4 ∧
      (StackRange.below stackPointer 64).contains (stackPointer.toNat - 48) 48 := by
  simp only [StackRange.below, StackRange.contains]
  omega

/-- A stack slot may be read back. -/
theorem stackSlotReadable (stackPointer : BitVec 32) (readable : Nat → Prop)
    (fits : 64 ≤ stackPointer.toNat) :
    (stackOnly (StackRange.below stackPointer 64) readable).read (stackPointer.toNat - 4) 4 := by
  intro byte low high
  left
  simp only [StackRange.below, StackRange.contains]
  omega

/-- Declared readable bytes may be read, wherever they are. -/
theorem declaredBytesReadable (range : StackRange) (address : Nat) (readable : Nat → Prop)
    (declared : ∀ byte, address ≤ byte → byte < address + 4 → readable byte) :
    (stackOnly range readable).read address 4 :=
  fun byte low high => .inr (declared byte low high)

/-! ## Stack-pointer depth

`LinkedTrace` requires the stack pointer to be within the range in every
state, so a range bounds how far `sp` moves, not only the bytes touched. -/

/-- Lowering `sp` 32 bytes below entry is outside a 16-byte range, even if no
byte below `sp` is ever touched: an interrupt handler sharing the stack would
start below the range. -/
theorem deepStackPointerRejected (stackPointer : BitVec 32) (machine : Machine)
    (fits : 32 ≤ stackPointer.toNat)
    (sp : machine.regs.get? Register.x2 = some (stackPointer - 32#32)) :
    ¬ (StackRange.below stackPointer 16).spWithin machine := by
  rintro ⟨current, read, low, _⟩
  rw [sp] at read
  cases read
  have value : (stackPointer - 32#32).toNat = stackPointer.toNat - 32 := by
    have := stackPointer.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  simp only [StackRange.below] at low
  omega

/-- Raising `sp` above its entry value is outside the range too. -/
theorem raisedStackPointerRejected (stackPointer : BitVec 32) (machine : Machine)
    (room : stackPointer.toNat + 16 < 2 ^ 32)
    (sp : machine.regs.get? Register.x2 = some (stackPointer + 16#32)) :
    ¬ (StackRange.below stackPointer 64).spWithin machine := by
  rintro ⟨current, read, _, high⟩
  rw [sp] at read
  cases read
  simp only [StackRange.below] at high
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simpa using room)] at high
  simp at high

/-- The range is inclusive: `sp` may reach exactly its bottom. -/
theorem bottomStackPointerAllowed (stackPointer : BitVec 32) (machine : Machine)
    (fits : 16 ≤ stackPointer.toNat)
    (sp : machine.regs.get? Register.x2 = some (stackPointer - 16#32)) :
    (StackRange.below stackPointer 16).spWithin machine := by
  have value : (stackPointer - 16#32).toNat = stackPointer.toNat - 16 := by
    have := stackPointer.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨_, sp, by simp only [StackRange.below]; omega, by simp only [StackRange.below]; omega⟩

/-- Every trace ends with the stack pointer within its range. -/
theorem finalStateWithinRange {images : List LinkedImage} {range : StackRange}
    {policy : AccessPolicy} {stop : BitVec 32} {count : Nat} {start final : Machine}
    (trace : LinkedTrace images range policy stop count start final) : range.spWithin final :=
  trace.finalSp

/-! ## Delegation

The machine layer does not restrict writes to the stack. A caller can grant a
callee a buffer in its own frame, and the stack-only policy refines that
larger policy, so a stack-only proof also serves the delegating caller. -/

/-- A policy that also lets the callee write one delegated word at `buffer`. -/
def withDelegatedWord (range : StackRange) (readable : Nat → Prop) (buffer : Nat) : AccessPolicy :=
  ⟨(stackOnly range readable).read,
    fun address width => range.contains address width ∨ (address = buffer ∧ width = 4)⟩

theorem delegatedWordWritable (range : StackRange) (readable : Nat → Prop) (buffer : Nat) :
    (withDelegatedWord range readable buffer).write buffer 4 := .inr ⟨rfl, rfl⟩

theorem stackOnlyRefinesDelegated (range : StackRange) (readable : Nat → Prop) (buffer : Nat) :
    (stackOnly range readable).refines (withDelegatedWord range readable buffer) :=
  ⟨fun _ _ allowed => allowed, fun _ _ allowed => .inl allowed⟩

end Riscfree.RV32.AccessTests
