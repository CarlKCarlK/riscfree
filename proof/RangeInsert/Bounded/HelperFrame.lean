import RangeInsert.Bounded.Helper

/-! The `delete_extra` helper's 64-byte stack frame: its 12-instruction
prologue saves `ra` and `s0`–`s9`, and its 13-instruction epilogue restores
them and returns. The frame's low words hold the deletion-key header that the
helper builds at offsets 8, 12, and 16. -/

namespace Riscfree.RangeInsert.Bounded.HelperFrame

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RawVec
open DeleteTable (instructions)
open Helper

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def frameBase (sp : Word) : Word := sp - 64

def OutsideFrame (sp : Word) (byte : Nat) : Prop :=
  byte < sp.toNat - 64 ∨ sp.toNat ≤ byte

-- The saved registers' frame offsets, in prologue order.
def savedOffsets : List Word := [60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20]

-- The deletion-key header's data pointer, length, and capacity words.
def headerOffsets : List Word := [8, 12, 16]

-- Every frame word the helper reads or writes.
def slotOffsets : List Word := savedOffsets ++ headerOffsets

structure Frame (base returnAddress : Word) (original : Machine) (initial : Snapshot) : Prop where
  entry : original = sync base original { initial with pc := 0 }
  link : initial.ra = returnAddress
  mode : MachineMode original returnAddress
  code : CodeImage instructions base original
  frameFits : 64 ≤ initial.sp.toNat
  codeOutside : ∀ byte, base.toNat ≤ byte → byte < base.toNat + 4 * instructions.length →
    OutsideFrame initial.sp byte
  readable : ∀ offset ∈ slotOffsets, Readable original (frameBase initial.sp + offset)
  writable : ∀ offset ∈ slotOffsets, Writable original (frameBase initial.sp + offset)

theorem frameAddress {sp : Word} (fits : 64 ≤ sp.toNat) (offset : Word)
    (small : offset.toNat ≤ 60) :
    (frameBase sp + offset).toNat = sp.toNat - 64 + offset.toNat := by
  have below := sp.isLt
  have noWrap : 64#32 ≤ sp := BitVec.le_def.mpr fits
  change ((sp - 64#32) + offset).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le noWrap]
  change (sp.toNat - 64 + offset.toNat) % 2 ^ 32 = _
  exact Nat.mod_eq_of_lt (by omega)

/-- Each saved register is in its frame slot. -/
structure Saved (memory : ByteMemory) (initial : Snapshot) : Prop where
  ra : WordAt memory (frameBase initial.sp + 60).toNat initial.ra
  s0 : WordAt memory (frameBase initial.sp + 56).toNat initial.s0
  s1 : WordAt memory (frameBase initial.sp + 52).toNat initial.s1
  s2 : WordAt memory (frameBase initial.sp + 48).toNat initial.s2
  s3 : WordAt memory (frameBase initial.sp + 44).toNat initial.s3
  s4 : WordAt memory (frameBase initial.sp + 40).toNat initial.s4
  s5 : WordAt memory (frameBase initial.sp + 36).toNat initial.s5
  s6 : WordAt memory (frameBase initial.sp + 32).toNat initial.s6
  s7 : WordAt memory (frameBase initial.sp + 28).toNat initial.s7
  s8 : WordAt memory (frameBase initial.sp + 24).toNat initial.s8
  s9 : WordAt memory (frameBase initial.sp + 20).toNat initial.s9

theorem storeOutside {sp : Word} (fits : 64 ≤ sp.toNat) {offset : Word}
    (small : offset.toNat ≤ 60) {byte : Nat} (outside : OutsideFrame sp byte)
    (memory : ByteMemory) (value : Word) :
    (storeWord memory (frameBase sp + offset).toNat value)[byte]? = memory[byte]? := by
  apply storeWordOutside
  rw [frameAddress fits offset small]
  unfold OutsideFrame at outside
  omega

theorem storeBaseOutside {sp : Word} (fits : 64 ≤ sp.toNat) {byte : Nat}
    (outside : OutsideFrame sp byte) (memory : ByteMemory) (value : Word) :
    (storeWord memory (frameBase sp).toNat value)[byte]? = memory[byte]? := by
  rw [← addLiteralZero (frameBase sp)]
  exact storeOutside fits (by decide) outside memory value

/-- Close `memory[byte]? = original.mem[byte]?` when `memory` is `original.mem`
after stores into the frame. -/
macro "frame_agree" fits:term : tactic =>
  `(tactic| (intro byte outside; dsimp only
             simp (disch := first | decide | exact outside) only
               [storeOutside $fits, storeBaseOutside $fits]))

theorem storeOther {sp : Word} (fits : 64 ≤ sp.toNat) {offset other : Word} {memory : ByteMemory}
    {value written : Word} (small : offset.toNat ≤ 60) (otherSmall : other.toNat ≤ 60)
    (apart : other.toNat + 4 ≤ offset.toNat ∨ offset.toNat + 4 ≤ other.toNat)
    (word : WordAt memory (frameBase sp + offset).toNat value) :
    WordAt (storeWord memory (frameBase sp + other).toNat written) (frameBase sp + offset).toNat value := by
  apply word.storeOther
  rw [frameAddress fits offset small, frameAddress fits other otherSmall]
  omega

theorem storeBaseOther {sp : Word} (fits : 64 ≤ sp.toNat) {offset : Word} {memory : ByteMemory}
    {value written : Word} (small : offset.toNat ≤ 60) (apart : 4 ≤ offset.toNat)
    (word : WordAt memory (frameBase sp + offset).toNat value) :
    WordAt (storeWord memory (frameBase sp).toNat written) (frameBase sp + offset).toNat value := by
  have bottom : (frameBase sp).toNat = sp.toNat - 64 := by
    have zero := frameAddress fits 0 (by decide)
    rw [addLiteralZero] at zero
    simpa using zero
  apply word.storeOther
  rw [frameAddress fits offset small, bottom]
  omega

theorem Frame.imageAt {base returnAddress : Word} {original : Machine} {initial : Snapshot}
    (frame : Frame base returnAddress original initial) (memory : ByteMemory)
    (agrees : ∀ byte, OutsideFrame initial.sp byte → memory[byte]? = original.mem[byte]?) :
    CodeImage instructions base { original with mem := memory } :=
  frame.code.withMemory memory fun byte low high =>
    agrees byte (frame.codeOutside byte low high)

/-- The prologue saves `ra` and `s0`–`s9` and lowers `sp` by 64. Only the
frame changes. -/
theorem Frame.prologue {base returnAddress : Word} {original : Machine} {initial : Snapshot}
    (frame : Frame base returnAddress original initial) :
    ∃ memory, run 12 (sync base original { initial with pc := 0 }) =
        some (sync base { original with mem := memory }
          { initial with pc := 0x30, sp := frameBase initial.sp }) ∧
      (∀ byte, OutsideFrame initial.sp byte → memory[byte]? = original.mem[byte]?) ∧
      Saved memory initial := by
  let machine := frame.mode.toMachineState
  have image := frame.imageAt
  have fits := frame.frameFits
  have lowered : initial.sp + 0xffffffc0#32 = frameBase initial.sp := by
    rw [frameBase, BitVec.sub_eq_add_neg]
    rfl
  constructor
  refine ⟨?_, ?_, ?_⟩
  · refine runStep (step00 machine (image original.mem fun _ _ => rfl) _ rfl) ?_
    simp only [lowered]
    refine runStep (step04 machine (image original.mem fun _ _ => rfl) _ rfl
      (frame.writable _ (by decide))) ?_
    refine runStep (step08 machine (image _ (by frame_agree fits)) _ rfl
      (frame.writable _ (by decide))) ?_
    refine runStep (step0c machine (image _ (by frame_agree fits)) _ rfl
      (frame.writable _ (by decide))) ?_
    refine runStep (step10 machine (image _ (by frame_agree fits)) _ rfl
      (frame.writable _ (by decide))) ?_
    refine runStep (step14 machine (image _ (by frame_agree fits)) _ rfl
      (frame.writable _ (by decide))) ?_
    refine runStep (step18 machine (image _ (by frame_agree fits)) _ rfl
      (frame.writable _ (by decide))) ?_
    refine runStep (step1c machine (image _ (by frame_agree fits)) _ rfl
      (frame.writable _ (by decide))) ?_
    refine runStep (step20 machine (image _ (by frame_agree fits)) _ rfl
      (frame.writable _ (by decide))) ?_
    refine runStep (step24 machine (image _ (by frame_agree fits)) _ rfl
      (frame.writable _ (by decide))) ?_
    refine runStep (step28 machine (image _ (by frame_agree fits)) _ rfl
      (frame.writable _ (by decide))) ?_
    exact runStep (step2c machine (image _ (by frame_agree fits)) _ rfl
      (frame.writable _ (by decide))) rfl
  · frame_agree fits
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, wordAtStore _ _ _⟩
    · iterate 10 (refine storeOther fits (by decide) (by decide) (by decide) ?_)
      exact wordAtStore _ _ _
    · iterate 9 (refine storeOther fits (by decide) (by decide) (by decide) ?_)
      exact wordAtStore _ _ _
    · iterate 8 (refine storeOther fits (by decide) (by decide) (by decide) ?_)
      exact wordAtStore _ _ _
    · iterate 7 (refine storeOther fits (by decide) (by decide) (by decide) ?_)
      exact wordAtStore _ _ _
    · iterate 6 (refine storeOther fits (by decide) (by decide) (by decide) ?_)
      exact wordAtStore _ _ _
    · iterate 5 (refine storeOther fits (by decide) (by decide) (by decide) ?_)
      exact wordAtStore _ _ _
    · iterate 4 (refine storeOther fits (by decide) (by decide) (by decide) ?_)
      exact wordAtStore _ _ _
    · iterate 3 (refine storeOther fits (by decide) (by decide) (by decide) ?_)
      exact wordAtStore _ _ _
    · iterate 2 (refine storeOther fits (by decide) (by decide) (by decide) ?_)
      exact wordAtStore _ _ _
    · iterate 1 (refine storeOther fits (by decide) (by decide) (by decide) ?_)
      exact wordAtStore _ _ _

/-- A store below the saved slots, such as into the deletion-key header,
keeps every saved register. -/
theorem Saved.storeLow {memory : ByteMemory} {initial : Snapshot}
    (saved : Saved memory initial) (fits : 64 ≤ initial.sp.toNat) {offset : Word}
    (low : offset.toNat + 4 ≤ 20) (value : Word) :
    Saved (storeWord memory (frameBase initial.sp + offset).toNat value) initial := by
  have small : offset.toNat ≤ 60 := by omega
  exact ⟨storeOther fits (by decide) small (Or.inl (Nat.le_trans low (by decide))) saved.ra,
    storeOther fits (by decide) small (Or.inl (Nat.le_trans low (by decide))) saved.s0,
    storeOther fits (by decide) small (Or.inl (Nat.le_trans low (by decide))) saved.s1,
    storeOther fits (by decide) small (Or.inl (Nat.le_trans low (by decide))) saved.s2,
    storeOther fits (by decide) small (Or.inl (Nat.le_trans low (by decide))) saved.s3,
    storeOther fits (by decide) small (Or.inl (Nat.le_trans low (by decide))) saved.s4,
    storeOther fits (by decide) small (Or.inl (Nat.le_trans low (by decide))) saved.s5,
    storeOther fits (by decide) small (Or.inl (Nat.le_trans low (by decide))) saved.s6,
    storeOther fits (by decide) small (Or.inl (Nat.le_trans low (by decide))) saved.s7,
    storeOther fits (by decide) small (Or.inl (Nat.le_trans low (by decide))) saved.s8,
    storeOther fits (by decide) small (Or.inl (Nat.le_trans low (by decide))) saved.s9⟩

def restore (initial state : Snapshot) (pc : Word) : Snapshot :=
  { state with
    pc := pc, sp := initial.sp, ra := initial.ra,
    s0 := initial.s0, s1 := initial.s1, s2 := initial.s2, s3 := initial.s3,
    s4 := initial.s4, s5 := initial.s5, s6 := initial.s6, s7 := initial.s7,
    s8 := initial.s8, s9 := initial.s9 }

/-- From `+0x12c`, the 13-instruction epilogue restores `ra` and `s0`–`s9` from any memory
that keeps the saved slots and the code, raises `sp` by 64, and returns. -/
theorem Frame.epilogue {base returnAddress : Word} {original : Machine} {initial : Snapshot}
    (frame : Frame base returnAddress original initial) (memory : ByteMemory)
    (image : CodeImage instructions base { original with mem := memory })
    (saved : Saved memory initial) (state : Snapshot) (atExit : state.pc = 0x12c#32)
    (lowered : state.sp = frameBase initial.sp) :
    run 13 (sync base { original with mem := memory } state) =
      some (sync base { original with mem := memory }
        (restore initial state (returnAddress - base))) := by
  let machine := frame.mode.toMachineState
  have raReadable : Readable original (state.sp + 0x3c#32) := by
    rw [lowered]; exact frame.readable 60 (by decide)
  have raSaved : WordAt memory (state.sp + 0x3c#32).toNat initial.ra := by
    rw [lowered]; exact saved.ra
  have s0Readable : Readable original (state.sp + 0x38#32) := by
    rw [lowered]; exact frame.readable 56 (by decide)
  have s0Saved : WordAt memory (state.sp + 0x38#32).toNat initial.s0 := by
    rw [lowered]; exact saved.s0
  have s1Readable : Readable original (state.sp + 0x34#32) := by
    rw [lowered]; exact frame.readable 52 (by decide)
  have s1Saved : WordAt memory (state.sp + 0x34#32).toNat initial.s1 := by
    rw [lowered]; exact saved.s1
  have s2Readable : Readable original (state.sp + 0x30#32) := by
    rw [lowered]; exact frame.readable 48 (by decide)
  have s2Saved : WordAt memory (state.sp + 0x30#32).toNat initial.s2 := by
    rw [lowered]; exact saved.s2
  have s3Readable : Readable original (state.sp + 0x2c#32) := by
    rw [lowered]; exact frame.readable 44 (by decide)
  have s3Saved : WordAt memory (state.sp + 0x2c#32).toNat initial.s3 := by
    rw [lowered]; exact saved.s3
  have s4Readable : Readable original (state.sp + 0x28#32) := by
    rw [lowered]; exact frame.readable 40 (by decide)
  have s4Saved : WordAt memory (state.sp + 0x28#32).toNat initial.s4 := by
    rw [lowered]; exact saved.s4
  have s5Readable : Readable original (state.sp + 0x24#32) := by
    rw [lowered]; exact frame.readable 36 (by decide)
  have s5Saved : WordAt memory (state.sp + 0x24#32).toNat initial.s5 := by
    rw [lowered]; exact saved.s5
  have s6Readable : Readable original (state.sp + 0x20#32) := by
    rw [lowered]; exact frame.readable 32 (by decide)
  have s6Saved : WordAt memory (state.sp + 0x20#32).toNat initial.s6 := by
    rw [lowered]; exact saved.s6
  have s7Readable : Readable original (state.sp + 0x1c#32) := by
    rw [lowered]; exact frame.readable 28 (by decide)
  have s7Saved : WordAt memory (state.sp + 0x1c#32).toNat initial.s7 := by
    rw [lowered]; exact saved.s7
  have s8Readable : Readable original (state.sp + 0x18#32) := by
    rw [lowered]; exact frame.readable 24 (by decide)
  have s8Saved : WordAt memory (state.sp + 0x18#32).toNat initial.s8 := by
    rw [lowered]; exact saved.s8
  have s9Readable : Readable original (state.sp + 0x14#32) := by
    rw [lowered]; exact frame.readable 20 (by decide)
  have s9Saved : WordAt memory (state.sp + 0x14#32).toNat initial.s9 := by
    rw [lowered]; exact saved.s9
  refine runStep (step12c machine image _ atExit _ raReadable raSaved) ?_
  refine runStep (step130 machine image _ rfl _ s0Readable s0Saved) ?_
  refine runStep (step134 machine image _ rfl _ s1Readable s1Saved) ?_
  refine runStep (step138 machine image _ rfl _ s2Readable s2Saved) ?_
  refine runStep (step13c machine image _ rfl _ s3Readable s3Saved) ?_
  refine runStep (step140 machine image _ rfl _ s4Readable s4Saved) ?_
  refine runStep (step144 machine image _ rfl _ s5Readable s5Saved) ?_
  refine runStep (step148 machine image _ rfl _ s6Readable s6Saved) ?_
  refine runStep (step14c machine image _ rfl _ s7Readable s7Saved) ?_
  refine runStep (step150 machine image _ rfl _ s8Readable s8Saved) ?_
  refine runStep (step154 machine image _ rfl _ s9Readable s9Saved) ?_
  refine runStep (step158 machine image _ rfl) ?_
  refine runStep (step15c machine image _ rfl returnAddress (by exact frame.link)
    frame.mode.returnLow frame.mode.returnNext) ?_
  have restored : frameBase initial.sp + 0x40#32 = initial.sp := BitVec.sub_add_cancel _ _
  simp only [lowered, restored]
  rfl

theorem Frame.returnFull {base returnAddress : Word} {original : Machine} {initial : Snapshot}
    (frame : Frame base returnAddress original initial) (memory : ByteMemory)
    (image : CodeImage instructions base { original with mem := memory })
    (saved : Saved memory initial) (state : Snapshot) (atReturn : state.pc = 0x114#32)
    (lowered : state.sp = frameBase initial.sp) (full : state.a0 = 1#32) :
    run 19 (sync base { original with mem := memory } state) =
      some (sync base { original with mem := memory }
        (restore initial { state with a0 := 1, a1 := 1, a2 := state.s8 } (returnAddress - base))) := by
  let machine := frame.mode.toMachineState
  let status : Snapshot := { state with pc := 0x120, a1 := state.a0, a2 := state.s8, a0 := state.s9 }
  let rejected : Snapshot := { status with pc := 0x128, a0 := 0#32 + 1#32 }
  have nonzero : status.a1 ≠ 0#32 := by change state.a0 ≠ 0#32; rw [full]; decide
  have recognized : rejected.a1 = rejected.a0 := full
  have afterAppend : run 6 (sync base { original with mem := memory } state) =
      some (sync base { original with mem := memory }
        { state with pc := 0x12c, a0 := 1, a1 := 1, a2 := state.s8 }) := by
    refine runStep (step114 machine image state atReturn) ?_
    refine runStep (step118 machine image _ rfl) ?_
    refine runStep (step11c machine image _ rfl) ?_
    have skip := step120 machine image status rfl
    rw [if_neg nonzero] at skip
    refine runStep skip ?_
    refine runStep (step124 machine image _ rfl) ?_
    have next := step128 machine image rejected rfl
    rw [if_pos recognized] at next
    refine runStep next ?_
    simp only [run, rejected, status, full]
    rfl
  rw [show 19 = 6 + 13 by decide, runAdd, afterAppend, Option.bind_some]
  exact frame.epilogue memory image saved _ rfl lowered

end Riscfree.RangeInsert.Bounded.HelperFrame
