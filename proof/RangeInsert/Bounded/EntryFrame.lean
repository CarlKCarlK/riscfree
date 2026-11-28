import RangeInsert.Empty.Execution

/-! The bounded entry point's 32-byte stack frame. Its prologue saves `ra`
and `s0`–`s5` at offsets 28 down to 4 and the map reference `a0` at offset 0.
The helper builds the deletion-key header in its own frame, so this frame
holds no scratch header. -/

namespace Riscfree.RangeInsert.Bounded.EntryFrame

open LeanRV32D RV32IM
open Riscfree.RV32 Riscfree.RawVec
open Empty (Snapshot)

def frameBase (sp : Word) : Word := sp - 32

def OutsideFrame (sp : Word) (byte : Nat) : Prop :=
  byte < sp.toNat - 32 ∨ sp.toNat ≤ byte

-- The saved registers' frame offsets, in prologue order.
def savedOffsets : List Word := [28, 24, 20, 16, 12, 8, 4]

theorem frameAddress {sp : Word} (fits : 32 ≤ sp.toNat) (offset : Word)
    (small : offset.toNat ≤ 28) :
    (frameBase sp + offset).toNat = sp.toNat - 32 + offset.toNat := by
  have below := sp.isLt
  have noWrap : 32#32 ≤ sp := BitVec.le_def.mpr fits
  change ((sp - 32#32) + offset).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le noWrap]
  change (sp.toNat - 32 + offset.toNat) % 2 ^ 32 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem frameBaseNat {sp : Word} (fits : 32 ≤ sp.toNat) : (frameBase sp).toNat = sp.toNat - 32 := by
  have address := frameAddress fits 0#32 (by decide)
  simpa only [BitVec.add_zero, show (0#32).toNat = 0 by decide, Nat.add_zero] using address

def push (sp offset value : Word) (memory : ByteMemory) : ByteMemory :=
  storeWord memory (frameBase sp + offset).toNat value

-- The map reference goes to the frame's base, which the store addresses as `sp`.
def pushBase (sp value : Word) (memory : ByteMemory) : ByteMemory :=
  storeWord memory (frameBase sp).toNat value

def pushed (memory : ByteMemory) (state : Snapshot) : ByteMemory :=
  memory |> push state.sp 28 state.ra |> push state.sp 24 state.s0
    |> push state.sp 20 state.s1 |> push state.sp 16 state.s2 |> push state.sp 12 state.s3
    |> push state.sp 8 state.s4 |> push state.sp 4 state.s5 |> pushBase state.sp state.a0

theorem pushOutside {sp : Word} (memory : ByteMemory) (offset value : Word)
    (fits : 32 ≤ sp.toNat) (small : offset.toNat ≤ 28) (byte : Nat)
    (outside : OutsideFrame sp byte) :
    (push sp offset value memory)[byte]? = memory[byte]? := by
  apply storeWordOutside
  rw [frameAddress fits offset small]
  unfold OutsideFrame at outside
  omega

theorem pushBaseOutside {sp : Word} (memory : ByteMemory) (value : Word)
    (fits : 32 ≤ sp.toNat) (byte : Nat) (outside : OutsideFrame sp byte) :
    (pushBase sp value memory)[byte]? = memory[byte]? := by
  apply storeWordOutside
  rw [frameBaseNat fits]
  unfold OutsideFrame at outside
  omega

theorem pushBaseOther {sp offset value written : Word} {memory : ByteMemory}
    (fits : 32 ≤ sp.toNat) (small : offset.toNat ≤ 28) (apart : 4 ≤ offset.toNat)
    (word : WordAt memory (frameBase sp + offset).toNat value) :
    WordAt (pushBase sp written memory) (frameBase sp + offset).toNat value := by
  apply word.storeOther
  rw [frameAddress fits offset small, frameBaseNat fits]
  omega

theorem pushOther {sp offset other value written : Word} {memory : ByteMemory}
    (fits : 32 ≤ sp.toNat) (small : offset.toNat ≤ 28) (otherSmall : other.toNat ≤ 28)
    (apart : other.toNat + 4 ≤ offset.toNat)
    (word : WordAt memory (frameBase sp + offset).toNat value) :
    WordAt (push sp other written memory) (frameBase sp + offset).toNat value := by
  apply word.storeOther
  rw [frameAddress fits offset small, frameAddress fits other otherSmall]
  omega

theorem savedWords (memory : ByteMemory) (state : Snapshot) (fits : 32 ≤ state.sp.toNat) :
    WordAt (pushed memory state) (frameBase state.sp + 28).toNat state.ra ∧
    WordAt (pushed memory state) (frameBase state.sp + 24).toNat state.s0 ∧
    WordAt (pushed memory state) (frameBase state.sp + 20).toNat state.s1 ∧
    WordAt (pushed memory state) (frameBase state.sp + 16).toNat state.s2 ∧
    WordAt (pushed memory state) (frameBase state.sp + 12).toNat state.s3 ∧
    WordAt (pushed memory state) (frameBase state.sp + 8).toNat state.s4 ∧
    WordAt (pushed memory state) (frameBase state.sp + 4).toNat state.s5 := by
  unfold pushed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    refine pushBaseOther fits (by decide) (by decide) ?_
    repeat refine pushOther fits (by decide) (by decide) (by decide) ?_
    exact wordAtStore _ _ _

/-- The prologue stores the map reference at the frame's base. -/
theorem mapRefWord (memory : ByteMemory) (state : Snapshot) :
    WordAt (pushed memory state) (frameBase state.sp).toNat state.a0 :=
  wordAtStore _ _ _

theorem pushedOutside (memory : ByteMemory) (initial : Snapshot)
    (fits : 32 ≤ initial.sp.toNat) (byte : Nat) (outside : OutsideFrame initial.sp byte) :
    (pushed memory initial)[byte]? = memory[byte]? := by
  unfold pushed
  rw [pushBaseOutside _ _ fits _ outside]
  iterate 7 rw [pushOutside _ _ _ fits (by decide) _ outside]

theorem pushedWord {memory : ByteMemory} {address : Nat} {value : Word} (initial : Snapshot)
    (fits : 32 ≤ initial.sp.toNat) (word : WordAt memory address value)
    (apart : ∀ byte, address ≤ byte → byte < address + 4 → OutsideFrame initial.sp byte) :
    WordAt (pushed memory initial) address value :=
  word.congr fun byte low high => pushedOutside memory initial fits byte (apart byte low high)

end Riscfree.RangeInsert.Bounded.EntryFrame
