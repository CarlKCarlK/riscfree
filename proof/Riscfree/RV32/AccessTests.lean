import Riscfree.RV32.StackBudget
import Riscfree.RV32.Decode

/-!
# Regression tests for the per-step access rules

Each test is a small routine and a kernel-checked theorem about every trace of
it. The negative tests show that no `CodeTrace` can start with an access the
contract forbids, whatever the machine holds: a store to a global outside the
stack, including a store of the value the global already holds and a store
that a later instruction would undo, and a load from memory that is neither
stack nor declared readable, including the routine's own code bytes. The
positive tests show that the rules admit a legitimate stack slot and declared
input bytes. Whole-routine positive tests are the routine proofs themselves:
`popcount128` reads its inputs, and the stack-using fixture writes its stack.

The instruction words are the real RV32 encodings of the listed assembly.
-/

namespace Riscfree.RV32.AccessTests

open LeanRV32D LeanRV32D.Functions RV32IM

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

/-- In code of at most four instructions, a trace that starts at `base` starts
with the first listed instruction. -/
theorem firstAtBase {code : Code} {base stackPointer : BitVec 32} {stackBytes count : Nat}
    {readable : Readable} {start final : Machine} (short : code.length ≤ 4)
    (atBase : start.regs.get? Register.PC = some base)
    (trace : CodeTrace code base stackPointer stackBytes readable (count + 1) start final) :
    ∃ (nonempty : 0 < code.length) (nextState : Machine),
      StepAccess stackPointer stackBytes readable code[0].2 start nextState := by
  obtain ⟨index, nextState, pc, access⟩ := trace.first
  rw [atBase] at pc
  have same := congrArg BitVec.toNat (Option.some.inj pc)
  have small : index.val * 4 < 2 ^ 32 := by have := index.isLt; omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at same
  have zero : index.val = 0 := by have := base.isLt; omega
  have nonempty : 0 < code.length := by have := index.isLt; omega
  refine ⟨nonempty, nextState, ?_⟩
  have : index = ⟨0, nonempty⟩ := Fin.ext zero
  subst this
  exact access

/-- A store retires in a trace only with its whole footprint on the stack. -/
theorem storeInside {stackPointer : BitVec 32} {stackBytes : Nat} {readable : Readable}
    {imm : BitVec 12} {source address : regidx} {width : Nat} {state nextState : Machine}
    {pointer : BitVec 32}
    (access : StepAccess stackPointer stackBytes readable (.STORE (imm, source, address, width))
      state nextState)
    (read : read_xreg (regidx_to_fin address) state = .ok pointer state) :
    StackContains stackPointer stackBytes (pointer + imm.signExtend 32).toNat width := by
  cases access with
  | none known => simp [NoMemoryAccess] at known
  | store _ stored inside _ =>
    rw [read] at stored
    cases stored
    exact inside

/-- A load retires in a trace only with its whole footprint on the stack or readable. -/
theorem loadAllowed {stackPointer : BitVec 32} {stackBytes : Nat} {readable : Readable}
    {imm : BitVec 12} {address destination : regidx} {isUnsigned : Bool} {width : Nat}
    {state nextState : Machine} {pointer : BitVec 32}
    (access : StepAccess stackPointer stackBytes readable
      (.LOAD (imm, address, destination, isUnsigned, width)) state nextState)
    (read : read_xreg (regidx_to_fin address) state = .ok pointer state) :
    ReadAllowed stackPointer stackBytes readable (pointer + imm.signExtend 32).toNat width := by
  cases access with
  | none known => simp [NoMemoryAccess] at known
  | load _ loaded allowed _ =>
    rw [read] at loaded
    cases loaded
    exact allowed

/-! ## Negative tests: unauthorized writes -/

/-- A store to a global outside the stack cannot retire, whatever the global
already holds: a volatile store of the value already there is rejected too. -/
theorem storeGlobalRejected {base stackPointer global : BitVec 32} {stackBytes count : Nat}
    {readable : Readable} {start final : Machine}
    (atBase : start.regs.get? Register.PC = some base)
    (pointer : read_xreg (regidx_to_fin (reg 11)) start = .ok global start)
    (outside : ¬ StackContains stackPointer stackBytes global.toNat 4) :
    ¬ CodeTrace storeGlobal base stackPointer stackBytes readable (count + 1) start final := by
  intro trace
  obtain ⟨_, _, access⟩ := firstAtBase (by decide) atBase trace
  have inside := storeInside access pointer
  simp only [BitVec.signExtend, BitVec.toNat_add] at inside
  exact outside (by simpa [Nat.mod_eq_of_lt global.isLt] using inside)

/-- A store that a later store undoes is rejected at the first store, even
though memory would end unchanged. -/
theorem storeThenRestoreRejected {base stackPointer global : BitVec 32} {stackBytes count : Nat}
    {readable : Readable} {start final : Machine}
    (atBase : start.regs.get? Register.PC = some base)
    (pointer : read_xreg (regidx_to_fin (reg 11)) start = .ok global start)
    (outside : ¬ StackContains stackPointer stackBytes global.toNat 4) :
    ¬ CodeTrace storeThenRestore base stackPointer stackBytes readable (count + 1) start final := by
  intro trace
  obtain ⟨_, _, access⟩ := firstAtBase (by decide) atBase trace
  have inside := storeInside access pointer
  simp only [BitVec.signExtend, BitVec.toNat_add] at inside
  exact outside (by simpa [Nat.mod_eq_of_lt global.isLt] using inside)

/-! ## Negative tests: unauthorized reads -/

/-- A load from memory that is neither stack nor declared readable cannot
retire. This covers a device register whose read has side effects. -/
theorem loadGlobalRejected {base stackPointer global : BitVec 32} {stackBytes count : Nat}
    {readable : Readable} {start final : Machine}
    (atBase : start.regs.get? Register.PC = some base)
    (pointer : read_xreg (regidx_to_fin (reg 11)) start = .ok global start)
    (forbidden : ¬ StackContains stackPointer stackBytes global.toNat 1 ∧ ¬ readable global.toNat) :
    ¬ CodeTrace loadGlobal base stackPointer stackBytes readable (count + 1) start final := by
  intro trace
  obtain ⟨_, _, access⟩ := firstAtBase (by decide) atBase trace
  have allowed := loadAllowed access pointer
  have first := allowed global.toNat (by simp) (by simp)
  rcases first with inStack | isReadable
  · exact forbidden.1 inStack
  · exact forbidden.2 isReadable

/-- Instruction fetches do not make code readable as data: a routine that
loads its own first instruction word is rejected unless its specification
declares those bytes readable. -/
theorem loadOwnCodeRejected {base stackPointer : BitVec 32} {stackBytes count : Nat}
    {readable : Readable} {start final : Machine}
    (atBase : start.regs.get? Register.PC = some base)
    (pointer : read_xreg (regidx_to_fin (reg 11)) start = .ok base start)
    (codeNotStack : ¬ StackContains stackPointer stackBytes base.toNat 1)
    (codeNotData : ¬ readable base.toNat) :
    ¬ CodeTrace loadGlobal base stackPointer stackBytes readable (count + 1) start final :=
  loadGlobalRejected atBase pointer ⟨codeNotStack, codeNotData⟩

/-! ## Positive tests: legitimate accesses -/

/-- A routine's own frame slot is on its stack: with a 64-byte budget, the
word at `sp - 4` and the 48 bytes below `sp` are inside. -/
theorem frameSlotsInside (stackPointer : BitVec 32) (fits : 64 ≤ stackPointer.toNat) :
    StackContains stackPointer 64 (stackPointer.toNat - 4) 4 ∧
      StackContains stackPointer 64 (stackPointer.toNat - 48) 48 := by
  unfold StackContains
  omega

/-- A stack slot may be read back. -/
theorem stackSlotReadable (stackPointer : BitVec 32) (readable : Readable)
    (fits : 64 ≤ stackPointer.toNat) :
    ReadAllowed stackPointer 64 readable (stackPointer.toNat - 4) 4 := by
  intro byte low high
  left
  unfold StackContains
  omega

/-- Declared readable bytes may be read, wherever they are. -/
theorem declaredBytesReadable (stackPointer : BitVec 32) (stackBytes address : Nat)
    (readable : Readable) (declared : ∀ byte, address ≤ byte → byte < address + 4 → readable byte) :
    ReadAllowed stackPointer stackBytes readable address 4 :=
  fun byte low high => .inr (declared byte low high)

/-! ## Stack-pointer depth

`CodeTrace` requires every state after a step to satisfy `StackDepth`, so the
requirement bounds how far `sp` moves, not only the bytes touched. -/

/-- Lowering `sp` 32 bytes below entry breaks a 16-byte requirement, even if
no byte below `sp` is ever touched: an interrupt handler sharing the stack
would start below the requirement. -/
theorem deepStackPointerRejected (stackPointer : BitVec 32) (machine : Machine)
    (fits : 32 ≤ stackPointer.toNat)
    (sp : machine.regs.get? Register.x2 = some (stackPointer - 32#32)) :
    ¬ StackDepth stackPointer 16 machine := by
  rintro ⟨current, read, low, _⟩
  rw [sp] at read
  cases read
  have value : (stackPointer - 32#32).toNat = stackPointer.toNat - 32 := by
    have := stackPointer.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  omega

/-- Raising `sp` above its entry value is rejected too. -/
theorem raisedStackPointerRejected (stackPointer : BitVec 32) (machine : Machine)
    (room : stackPointer.toNat + 16 < 2 ^ 32)
    (sp : machine.regs.get? Register.x2 = some (stackPointer + 16#32)) :
    ¬ StackDepth stackPointer 64 machine := by
  rintro ⟨current, read, _, high⟩
  rw [sp] at read
  cases read
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simpa using room)] at high
  simp at high

/-- The bound is inclusive: `sp` may reach exactly the bottom of the requirement. -/
theorem bottomStackPointerAllowed (stackPointer : BitVec 32) (machine : Machine)
    (fits : 16 ≤ stackPointer.toNat)
    (sp : machine.regs.get? Register.x2 = some (stackPointer - 16#32)) :
    StackDepth stackPointer 16 machine := by
  have value : (stackPointer - 16#32).toNat = stackPointer.toNat - 16 := by
    have := stackPointer.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨_, sp, by omega, by omega⟩

/-- Every state a trace reaches stays within the bound: here, the final state
of any trace that starts at the entry stack pointer. -/
theorem finalStateWithinDepth {code : Code} {base stackPointer : BitVec 32}
    {stackBytes count : Nat} {readable : Readable} {start final : Machine}
    (trace : CodeTrace code base stackPointer stackBytes readable count start final)
    (entry : start.regs.get? Register.x2 = some stackPointer) :
    StackDepth stackPointer stackBytes final :=
  trace.finalDepth (StackDepth.atEntry entry)

end Riscfree.RV32.AccessTests
