import Routines.BoundedVec.Access
import Routines.BoundedVec.Memory
import Riscfree.RV32.Memmove.Body

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 BorrowedRawVec

variable {stride : Nat} {indirect : Bool} {args : BoundedVec.InsertArgs}
  {image : ExecutableImage} {resume sp : Word} {stackBytes : Nat} {m : Machine}

def lengthReader (args : BoundedVec.InsertArgs) : CallerRegion :=
  ⟨lengthRange args.toInsertArgs, true, false, false⟩

def capacityReader (args : BoundedVec.InsertArgs) : CallerRegion :=
  ⟨⟨args.header.toNat + 4, 4⟩, true, false, false⟩

def dataReader (args : BoundedVec.InsertArgs) : CallerRegion :=
  ⟨⟨args.header.toNat, 4⟩, true, false, false⟩

theorem lengthReaderMember : lengthReader args ∈ BoundedVec.regions stride indirect args := by
  by_cases bad : BoundedVec.invalid args
  · simp [BoundedVec.regions, lengthReader, bad]
  · by_cases full : BoundedVec.full args = true <;>
      simp [BoundedVec.regions, lengthReader, bad, full]

theorem capacityReaderMember (valid : ¬ BoundedVec.invalid args) :
    capacityReader args ∈ BoundedVec.regions stride indirect args := by
  simp only [BoundedVec.regions, if_neg valid]
  split <;> exact List.mem_cons_of_mem _ List.mem_cons_self

theorem dataReaderMember (valid : ¬ BoundedVec.invalid args) (room : BoundedVec.full args = false) :
    dataReader args ∈ BoundedVec.regions stride indirect args := by
  simp only [BoundedVec.regions, if_neg valid, room, Bool.false_eq_true, if_false]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))

def tailReader (stride : Nat) (args : BoundedVec.InsertArgs) : CallerRegion :=
  ⟨⟨args.data.toNat + stride * args.index.toNat,
    stride * (args.length.toNat - args.index.toNat)⟩, true, false, false⟩

def tailWriter (stride : Nat) (args : BoundedVec.InsertArgs) : CallerRegion :=
  ⟨BoundedVec.touched stride args, false, true, false⟩

def lengthWriter (args : BoundedVec.InsertArgs) : CallerRegion :=
  ⟨lengthRange args.toInsertArgs, false, true, false⟩

theorem tailReaderMember (valid : ¬ BoundedVec.invalid args) (room : BoundedVec.full args = false) :
    tailReader stride args ∈ BoundedVec.regions stride indirect args := by
  simp [BoundedVec.regions, tailReader, valid, room]

theorem tailWriterMember (valid : ¬ BoundedVec.invalid args) (room : BoundedVec.full args = false) :
    tailWriter stride args ∈ BoundedVec.regions stride indirect args := by
  simp [BoundedVec.regions, tailWriter, valid, room]

theorem lengthWriterMember (valid : ¬ BoundedVec.invalid args) (room : BoundedVec.full args = false) :
    lengthWriter args ∈ BoundedVec.regions stride indirect args := by
  simp [BoundedVec.regions, lengthWriter, valid, room]

/-- Select the initialized element and its byte offset for a tail access. -/
private theorem tailElement {Element : Type} (ops : Elements Element) {xs : List Element}
    {index off : Nat} (valid : index ≤ xs.length) (inside : off < ops.stride * (xs.length - index)) :
    ∃ i value k, xs[i]? = some value ∧ k < ops.stride ∧ off + ops.stride * index = ops.stride * i + k ∧
      (off % 4 = 0 → k % 4 = 0 ∧ k + 4 ≤ ops.stride) := by
  let i := index + off / ops.stride
  let k := off % ops.stride
  have kSmall := Nat.mod_lt off ops.positive
  have decompose := Nat.mod_add_div off ops.stride
  have iSmall : i < xs.length := by
    have lt := Nat.div_lt_of_lt_mul inside
    omega
  refine ⟨i, xs[i], k, List.getElem?_eq_getElem iSmall, kSmall, ?_, ?_⟩
  · dsimp [i, k]; rw [Nat.mul_add]; omega
  · intro aligned
    dsimp [k]
    rcases ops.width with h | h <;> rw [h] at kSmall ⊢ <;> omega

/-- Build the child copy contract from the caller's initialized elements and
owned regions. The source and destination can overlap. -/
theorem tailCopy {Element : Type} (ops : Elements Element) {xs : List Element}
    {frame : Machine} {body : LinkedImage}
    (entry : MachineEntry image resume sp stackBytes (BoundedVec.regions ops.stride indirect args) m)
    (bodyMember : body ∈ image.program.images image.entry) (bodyReserved : ReservedText image body)
    (bodyCode : body.code = Memmove.body)
    (rep : BoundedVec.representation ops.stride ops.holds frame.mem args.toStorage xs)
    (len : args.length.toNat = xs.length)
    (valid : ¬ BoundedVec.invalid args) (room : BoundedVec.full args = false)
    (access : ∀ region ∈ BoundedVec.regions ops.stride indirect args, BoundedVec.accessible m region)
    (pma : frame.regs.get? Register.pma_regions = m.regs.get? Register.pma_regions) :
    Memmove.AlignedCopy body.base (Policy image sp stackBytes (BoundedVec.regions ops.stride indirect args) m)
      frame (args.data.toNat + ops.stride * args.index.toNat)
      (args.data.toNat + ops.stride * (args.index.toNat + 1))
      (ops.stride * (args.length.toNat - args.index.toNat)) := by
  have shape := rep.1.1
  have cap := rep.1.2.1
  have dataAligned := shape.2.2.2.2.1
  have endFits := rep.2
  change args.data.toNat + ops.stride * args.capacity.toNat < 2 ^ 32 at endFits
  have before : args.index.toNat ≤ args.length.toNat := by
    unfold BoundedVec.invalid at valid
    omega
  have capacity : args.length.toNat < args.capacity.toNat := by
    have unequal : args.length ≠ args.capacity := fun same => by simp [BoundedVec.full, same] at room
    have unequalNat : args.length.toNat ≠ args.capacity.toNat :=
      fun same => unequal (BitVec.eq_of_toNat_eq same)
    omega
  let src := args.data.toNat + ops.stride * args.index.toNat
  let dst := args.data.toNat + ops.stride * (args.index.toNat + 1)
  let count := ops.stride * (args.length.toNat - args.index.toNat)
  let reader := tailReader ops.stride args
  let writer := tailWriter ops.stride args
  have readIn : reader ∈ BoundedVec.regions ops.stride indirect args := tailReaderMember valid room
  have writeIn : writer ∈ BoundedVec.regions ops.stride indirect args := tailWriterMember valid room
  have ranges : src + count ≤ dst + count ∧ dst + count ≤ args.data.toNat + ops.stride * args.capacity.toNat := by
    dsimp [src, dst, count]
    rcases ops.width with h | h <;> rw [h] at * <;> omega
  have aligned : src % 4 = 0 ∧ dst % 4 = 0 ∧ count % 4 = 0 := by
    dsimp [src, dst, count]
    rcases ops.width with h | h <;> rw [h] <;> omega
  have readBytes (i width : Nat) (fits : i + width ≤ count) (size : width ∈ [1, 4])
      (align : (src + i) % width = 0) := by
    have positive : 0 < width := by simp at size; omega
    exact regionRead entry readIn (access _ readIn) rfl size align
      (by change 0 < width ∧ src ≤ src + i ∧ src + i + width ≤ src + count; omega)
  have writeBytes (i width : Nat) (fits : i + width ≤ count) (size : width ∈ [1, 4])
      (align : (dst + i) % width = 0) := by
    have positive : 0 < width := by simp at size; omega
    exact regionWrite entry writeIn (access _ writeIn) rfl size align (by
      change 0 < width ∧ src ≤ dst + i ∧
        dst + i + width ≤ src + ops.stride * (args.length.toNat + 1 - args.index.toNat)
      change i + width ≤ ops.stride * (args.length.toNat - args.index.toNat) at fits
      dsimp [src, dst]
      rcases ops.width with h | h <;> simp only [h] at fits ⊢ <;> omega)
  refine ⟨by omega, by omega, aligned.1, aligned.2.1, aligned.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i inside
    obtain ⟨slot, value, k, selected, small, eq, _⟩ := tailElement ops (xs := xs)
      (index := args.index.toNat) (off := i) (by omega) (by simpa [count, len] using inside)
    rw [show src + i = args.data.toNat + ops.stride * slot + k by dsimp [src]; omega]
    exact ops.byte (rep.1.2.2.2 slot value selected) k small
  · intro i multiple within
    have width := ops.positive
    obtain ⟨slot, value, k, selected, _, eq, place⟩ := tailElement ops (xs := xs)
      (index := args.index.toNat) (off := i) (by omega) (by simpa [count, len] using (show i < count by omega))
    obtain ⟨word, atWord⟩ := ops.words (rep.1.2.2.2 slot value selected) k
      (place multiple).1 (place multiple).2
    exact ⟨word, (show args.data.toNat + ops.stride * slot + k = src + i by dsimp [src]; omega) ▸ atWord⟩
  · refine ⟨fun i h => readBytes i 1 (by omega) (by decide) (by omega),
      fun i h => writeBytes i 1 (by omega) (by decide) (by omega), ?_, ?_, ?_⟩
    · intro pointer low high
      have eq : src + (pointer.toNat - src) = pointer.toNat := by omega
      exact ((eq ▸ readBytes (pointer.toNat - src) 1 (by omega) (by decide) (by omega)).2).byte pma
    · intro pointer low high
      have eq : dst + (pointer.toNat - dst) = pointer.toNat := by omega
      exact ((eq ▸ writeBytes (pointer.toNat - dst) 1 (by omega) (by decide) (by omega)).2).byte pma
    · intro i inside
      by_contra! within
      have wr := writeBytes i 1 (by omega) (by decide) (by omega)
      rw [← bodyCode] at within
      have apart := callPolicyImmutableWidth entry bodyMember (LinkedImage.prefixOfSelf body)
        bodyReserved _ _ wr.1 _ within.1 within.2
      omega
  · exact fun i alignedI within => readBytes i 4 within (by decide) (by omega)
  · exact fun i alignedI within => writeBytes i 4 within (by decide) (by omega)

theorem ownedMembers :
    ∀ region ∈ ([⟨headerRange args.toStorage, false, false, false⟩,
        ⟨backingRange stride args.toStorage, false, false, false⟩] : List CallerRegion) ++
      (if indirect then [⟨BoundedVec.resultRange args, false, false, false⟩] else []),
      region ∈ BoundedVec.regions stride indirect args := by
  intro region member
  by_cases bad : BoundedVec.invalid args <;> by_cases full : BoundedVec.full args = true <;>
    cases indirect <;> simp [BoundedVec.regions, bad, full] at member ⊢ <;> tauto

theorem preservesCallerOfStackOnly
    (entry : MachineEntry image resume sp stackBytes (BoundedVec.regions stride indirect args) m)
    {final : Machine} (only : StackOnly m final sp stackBytes) :
    BoundedVec.preservesCaller stride indirect args m final [] := by
  rintro byte ⟨range, member, inside⟩ _
  let region : CallerRegion := ⟨range, false, false, false⟩
  have included : region ∈ BoundedVec.regions stride indirect args := by
    apply ownedMembers
    cases indirect <;> simpa [region] using member
  exact only byte (regionOffStack entry included inside)

/-- Permitted caller writes on a returning path, using the specification's ranges. -/
def returnWrites (stride : Nat) (indirect : Bool) (args : BoundedVec.InsertArgs) : List ByteRange :=
  (if BoundedVec.full args then [] else [lengthRange args.toInsertArgs, BoundedVec.touched stride args]) ++
    (if indirect then [BoundedVec.pairResultWrite args] else [])

theorem writesListed (valid : ¬ BoundedVec.invalid args) {region : CallerRegion}
    (member : region ∈ BoundedVec.regions stride indirect args) (write : region.write = true) :
    region.range ∈ returnWrites stride indirect args := by
  by_cases full : BoundedVec.full args = true <;> cases indirect <;>
    simp [BoundedVec.regions, valid, full, List.mem_cons] at member <;>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [returnWrites]

theorem preservesCallerOfMemoryFrame
    (entry : MachineEntry image resume sp stackBytes (BoundedVec.regions stride indirect args) m)
    (valid : ¬ BoundedVec.invalid args) {final : Machine}
    (memory : MemoryFrame (callPolicy image (StackRange.below sp stackBytes)
      (BoundedVec.regions stride indirect args)) m final) :
    BoundedVec.preservesCaller stride indirect args m final (returnWrites stride indirect args) := by
  rintro byte ⟨range, member, inside⟩ outside
  let object : CallerRegion := ⟨range, false, false, false⟩
  have included : object ∈ BoundedVec.regions stride indirect args := by
    apply ownedMembers
    cases indirect <;> simpa [object] using member
  have offStack := regionOffStack entry included inside
  apply memory
  rintro address width ⟨_, onStack | ⟨region, listed, write, within⟩⟩ low high
  · obtain ⟨_, first, last⟩ := onStack
    simp only [StackRange.below] at first last
    omega
  · apply outside _ (writesListed valid listed write)
    exact ⟨by decide, by have := within.2.1; omega, by have := within.2.2; omega⟩

theorem lengthWriteAllowed
    (entry : MachineEntry image resume sp stackBytes (BoundedVec.regions stride indirect args) m)
    (valid : ¬ BoundedVec.invalid args) (room : BoundedVec.full args = false)
    (access : ∀ region ∈ BoundedVec.regions stride indirect args, BoundedVec.accessible m region)
    (aligned : args.header.toNat % 4 = 0) :
    (Policy image sp stackBytes (BoundedVec.regions stride indirect args) m).write (args.header.toNat + 8) 4 := by
  have member : lengthWriter args ∈ BoundedVec.regions stride indirect args := lengthWriterMember valid room
  exact regionWrite entry member (access _ member) rfl (by decide) (by omega) ⟨by decide, by rfl, by rfl⟩

theorem slotWriteAllowed
    (entry : MachineEntry image resume sp stackBytes (BoundedVec.regions stride indirect args) m)
    (valid : ¬ BoundedVec.invalid args) (room : BoundedVec.full args = false)
    (access : ∀ region ∈ BoundedVec.regions stride indirect args, BoundedVec.accessible m region)
    (aligned : args.data.toNat % 4 = 0) (width : stride = 4 ∨ stride = 8)
    (off : Nat) (offAligned : off % 4 = 0) (offFits : off + 4 ≤ stride) :
    (Policy image sp stackBytes (BoundedVec.regions stride indirect args) m).write
      (args.data.toNat + stride * args.index.toNat + off) 4 := by
  have member : tailWriter stride args ∈ BoundedVec.regions stride indirect args := tailWriterMember valid room
  have validIndex : args.index.toNat ≤ args.length.toNat := Nat.le_of_not_gt valid
  apply regionWrite entry member (access _ member) rfl (by decide)
  · rcases width with rfl | rfl <;> omega
  · refine ⟨by decide, ?_, ?_⟩
    · change args.data.toNat + stride * args.index.toNat ≤ _
      omega
    · change args.data.toNat + stride * args.index.toNat + off + 4 ≤
        args.data.toNat + stride * args.index.toNat + stride * (args.length.toNat + 1 - args.index.toNat)
      rcases width with rfl | rfl <;> omega

theorem resultWriteAllowed {image : ExecutableImage} {args : BoundedVec.InsertArgs}
    {resume sp : Word} {stackBytes : Nat} {m : Machine}
    (entry : MachineEntry image resume sp stackBytes (BoundedVec.regions 8 true args) m)
    (valid : ¬ BoundedVec.invalid args)
    (access : ∀ region ∈ BoundedVec.regions 8 true args, BoundedVec.accessible m region)
    (layout : BoundedVec.pairResultLayout args 8) (offset : Nat)
    (aligned : offset % 4 = 0)
    (fits : offset + 4 ≤ (BoundedVec.pairResultWrite args).size) :
    (Policy image sp stackBytes (BoundedVec.regions 8 true args) m).write
      (args.resultPointer.toNat + offset) 4 := by
  let region : CallerRegion := ⟨BoundedVec.pairResultWrite args, false, true, false⟩
  have member : region ∈ BoundedVec.regions 8 true args := by
    by_cases full : BoundedVec.full args = true <;> simp [region, BoundedVec.regions, valid, full]
  exact regionWrite entry member (access _ member) rfl (by decide) (by have := layout.2.1; omega)
    ⟨by decide, by change args.resultPointer.toNat ≤ _; omega, by
      change args.resultPointer.toNat + offset + 4 ≤
        args.resultPointer.toNat + (BoundedVec.pairResultWrite args).size
      omega⟩

theorem resultOffStack {image : ExecutableImage} {args : BoundedVec.InsertArgs}
    {resume sp : Word} {stackBytes : Nat} {m : Machine}
    (entry : MachineEntry image resume sp stackBytes (BoundedVec.regions 8 true args) m)
    {byte : Nat} (within : (BoundedVec.resultRange args).contains byte 1) :
    byte < sp.toNat - stackBytes ∨ sp.toNat ≤ byte :=
  regionOffStack entry (ownedMembers ⟨BoundedVec.resultRange args, false, false, false⟩
    (List.mem_append_right _ List.mem_cons_self)) within

end Routines.BoundedVec
