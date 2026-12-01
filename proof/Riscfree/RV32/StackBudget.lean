import Riscfree.RV32.FirstReturn

/-!
# Reviewed stack budgets

A routine's statement names a stack budget that a reviewer approves: the most
stack, in bytes below the entry stack pointer, that any caller must supply.
The proof chooses the implementation's own requirement, at most the budget.

The budget must stay below `maxStackBudget`. Every admissible stack region of
`S` bytes, `[sp - S, sp)` with `S ≤ sp ≤ 2^32 - 16` and `sp` 16-aligned,
contains `[2^32 - 16 - S, S)`. Once that range is nonempty, a store to a fixed
address in it counts as a stack write for every caller, which is how an
unreviewed stack size of `0x80002000` let a routine write a global at
`0x80001f58` (`largeStackContainsAddress`). Within `maxStackBudget`, every
address lies outside some admissible stack (`noCommonStackAddress`), so a
proof that must cover every caller cannot treat a fixed address as stack.
-/

namespace Riscfree.RV32

/-- The largest budget for which no address lies in every admissible stack. -/
def maxStackBudget : Nat := 2 ^ 31 - 16

/-- A reviewed statement with a stack budget: the budget is within
`maxStackBudget`, and for some requirement within it, the routine is correct
for every caller that supplies that much stack, and the coverage clause holds. -/
def WithinStackBudget (budget : Nat) (correct coverage : Nat → Prop) : Prop :=
  budget ≤ maxStackBudget ∧ ∃ stackBytes ≤ budget, correct stackBytes ∧ coverage stackBytes

/-- Within `maxStackBudget`, every address lies outside some admissible stack. -/
theorem noCommonStackAddress {budget : Nat} (bounded : budget ≤ maxStackBudget) (address : Nat) :
    ∃ stackPointer : BitVec 32, stackPointer.toNat % 16 = 0 ∧ budget ≤ stackPointer.toNat ∧
      ¬ StackContains stackPointer budget address 1 := by
  unfold maxStackBudget at bounded
  by_cases low : address < 2 ^ 31
  · -- The highest stack starts above every address below `2^31`.
    refine ⟨BitVec.ofNat 32 (2 ^ 32 - 16), ?_, ?_, ?_⟩ <;>
      simp only [BitVec.toNat_ofNat, StackContains] <;> omega
  · -- The lowest stack that fits the budget ends at or below `2^31`.
    refine ⟨BitVec.ofNat 32 ((budget + 15) / 16 * 16), ?_, ?_, ?_⟩ <;>
      simp only [BitVec.toNat_ofNat, StackContains] <;> omega

/-- Why the budget is capped: every admissible stack of `0x80002000` bytes
contains the address `0x80001f58`. -/
theorem largeStackContainsAddress (stackPointer : BitVec 32)
    (fits : 0x80002000 ≤ stackPointer.toNat) :
    StackContains stackPointer 0x80002000 0x80001f58 1 := by
  have := stackPointer.isLt
  unfold StackContains
  omega

/-! ## Monotonicity

A caller that supplies more stack than a routine needs satisfies the entry
premises for the smaller requirement, so a routine's theorem for its own
requirement applies to every caller that supplies the reviewed budget. -/

theorem StackContains.shrink {stackPointer : BitVec 32} {small large address width : Nat}
    (le : small ≤ large) (inside : StackContains stackPointer small address width) :
    StackContains stackPointer large address width := by
  unfold StackContains at *
  omega

theorem CallEntry.shrink {code : Code} {base returnAddress stackPointer : BitVec 32}
    {small large : Nat} {machine : Machine} (le : small ≤ large)
    (entry : CallEntry code base returnAddress stackPointer large machine) :
    CallEntry code base returnAddress stackPointer small machine where
  pc := entry.pc
  nextPC := entry.nextPC
  mode := entry.mode
  registers := entry.registers
  image := entry.image
  returnOutside := entry.returnOutside
  sp := entry.sp
  stackAligned := entry.stackAligned
  stackFits := Nat.le_trans le entry.stackFits
  stackWritable := fun address width size aligned inside =>
    entry.stackWritable address width size aligned (inside.shrink le)
  codeOutsideStack := fun address low high inside =>
    entry.codeOutsideStack address low high (inside.shrink le)

/-- Memory outside the smaller stack is also outside the larger one. -/
theorem StackFrame.grow {stackPointer : BitVec 32} {small large : Nat} {start final : Machine}
    (le : small ≤ large) (frame : StackFrame stackPointer small start final) :
    StackFrame stackPointer large start final :=
  fun address outside => frame address (fun inside => outside (inside.shrink le))

end Riscfree.RV32
