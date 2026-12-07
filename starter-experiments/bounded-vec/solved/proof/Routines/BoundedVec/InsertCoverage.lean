import Routines.BoundedVec.WitnessCode
import Routines.BoundedVec.InsertAccess

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 BorrowedRawVec

private def populate (ops : Elements Element) : List Element → Nat → ByteMemory → ByteMemory
  | [], _, memory => memory
  | value :: tail, address, memory =>
    ops.store (populate ops tail (address + ops.stride) memory) address value

private theorem populateOutside (ops : Elements Element) (values : List Element) (base : Nat)
    (memory : ByteMemory) (byte : Nat) (outside : byte < base ∨ base + ops.stride * values.length ≤ byte) :
    (populate ops values base memory)[byte]? = memory[byte]? := by
  induction values generalizing base with
  | nil => rfl
  | cons value tail ih =>
    simp only [List.length_cons, Nat.mul_succ] at outside
    rw [populate, ops.outside _ _ _ _ (by omega), ih _ (by omega)]

private theorem populateAt (ops : Elements Element) (values : List Element) (base : Nat)
    (memory : ByteMemory) (i : Nat) (value : Element) (selected : values[i]? = some value) :
    ops.holds (populate ops values base memory) (base + ops.stride * i) value := by
  induction values generalizing base i with
  | nil => simp at selected
  | cons first tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
      subst value
      simpa only [Nat.mul_zero, Nat.add_zero, populate] using ops.here _ base first
    | succ i =>
      have word := ih (base + ops.stride) i (by simpa using selected)
      rw [show base + ops.stride * (i + 1) = base + ops.stride + ops.stride * i by
        rw [Nat.mul_succ]; omega, populate]
      exact ops.congruent word fun byte low _ => ops.outside _ _ _ _ (Or.inr (by omega))

private def witnessArgs (input : InsertInput Element) : BoundedVec.InsertArgs :=
  ⟨⟨⟨0x90000000, 4, input.capacity⟩, BitVec.ofNat 32 input.elements.length, input.index⟩, 0x90000020⟩

private def witnessState (base : Word) (args : BoundedVec.InsertArgs) (indirect : Bool)
    (low high : Word) : Concrete.Snapshot :=
  ⟨base, fun reg => if reg = 1 then 0x2000 else if reg = 2 then 0x90001000 else
    if indirect then
      if reg = 10 then args.resultPointer else if reg = 11 then args.header else
      if reg = 12 then args.index else if reg = 13 then low else if reg = 14 then high else 0
    else if reg = 10 then args.header else if reg = 11 then args.index else if reg = 12 then low else 0⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2500000 in
/-- Place the concrete caller objects away from the linked code and the stack.
The entire capacity fits below the linked load range, even at the domain limit. -/
theorem insertionCoverage (ops : Elements Element) (indirect : Bool)
    (abi : Machine → BoundedVec.InsertArgs → Element → Prop) (result : Machine → BoundedVec.InsertArgs → Bool → Element → Prop)
    (lo hi : Element → Word)
    (abiOK : ∀ frame base input, let args := witnessArgs input
      let state := witnessState base args indirect (lo input.value) (hi input.value)
      abi (sync 0 frame state) args input.value)
    (image : ExecutableImage) (trap : Nat)
    (distinct : image.program.Disjoint image.entry)
    (codeBounds : ∀ t ∈ image.program.images image.entry,
      0x80000000 ≤ t.base.toNat ∧ t.base.toNat + 4 * t.code.length ≤ 0x90000000 ∧ t.base.toNat % 4 = 0)
    (reservedBounds : ∀ r ∈ image.reserved, 0x80000000 ≤ r.start ∧ r.start + r.size ≤ 0x90000000)
    (constants : image.constants = none) :
    ∀ input, (BoundedVec.insertBehavior ops.stride trap indirect ops.holds abi result).domain input →
      ∃ args resume sp machine,
        OutcomeAdmissible (BoundedVec.insertBehavior ops.stride trap indirect ops.holds abi result)
          image 64 args input resume sp machine := by
  intro input domain
  obtain ⟨lenCap, cap⟩ := domain
  let args := witnessArgs input
  have len : args.length.toNat = input.elements.length :=
    Nat.mod_eq_of_lt (by have := input.capacity.isLt; omega)
  have capEnd : 4 + ops.stride * input.capacity.toNat ≤ 0x80000000 := by
    rcases ops.width with h | h <;> rw [h] at cap ⊢ <;> omega
  have elementsEnd : 4 + ops.stride * input.elements.length ≤ 0x80000000 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ lenCap) _) capEnd
  let baseFrame := Witness.machine [] [] [] image.entry
  let code := loadImages (image.program.images image.entry) baseFrame.mem
  let header := storeWord (storeWord (storeWord code 0x90000000 4) 0x90000004 input.capacity)
    0x90000008 args.length
  let memory := populate ops input.elements 4 header
  let frame : Machine := { baseFrame with mem := memory }
  let state := witnessState image.entry args indirect (lo input.value) (hi input.value)
  let m := sync 0 frame state
  have system : Concrete.System baseFrame := Concrete.witnessSystem [] [] image.entry
  have systemFrame : Concrete.System frame := system.withMemory memory
  have allOwned : ∀ region ∈ BoundedVec.regions ops.stride indirect args,
      (4 ≤ region.range.start ∧ region.range.start + region.range.size ≤ 0x80000000) ∨
      (0x90000000 ≤ region.range.start ∧ region.range.start + region.range.size ≤ 0x9000002c) := by
    intro region member
    change 4 + ops.stride * args.capacity.toNat ≤ 0x80000000 at capEnd
    by_cases bad : BoundedVec.invalid args
    · have bad' : args.length.toNat < args.index.toNat := bad
      cases indirect <;>
        simp [BoundedVec.regions, bad, List.mem_cons] at member <;>
        rcases member with rfl | rfl | rfl | rfl <;>
        dsimp [lengthRange, backingRange, headerRange, BoundedVec.resultRange, args, witnessArgs] at * <;> omega
    · have indexBound : args.index.toNat ≤ args.length.toNat := Nat.le_of_not_gt bad
      by_cases full : BoundedVec.full args = true
      · cases indirect <;>
          simp [BoundedVec.regions, bad, full, List.mem_cons] at member <;>
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp [lengthRange, backingRange, headerRange, BoundedVec.resultRange,
            BoundedVec.pairResultWrite, full, args, witnessArgs] at * <;> (try simp [full]) <;> omega
      · have capMore : args.length.toNat < args.capacity.toNat := by
          have neq : args.length.toNat ≠ args.capacity.toNat := by
            intro eq
            exact full (by simp [BoundedVec.full, BitVec.eq_of_toNat_eq eq])
          change input.elements.length ≤ args.capacity.toNat at lenCap
          omega
        cases indirect <;>
          simp [BoundedVec.regions, bad, full, List.mem_cons] at member <;>
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp [lengthRange, backingRange, headerRange, BoundedVec.resultRange,
            BoundedVec.pairResultWrite, BoundedVec.touched, affected, args, witnessArgs] at * <;>
          (try simp only [if_neg full]) <;>
          first | omega | (rcases ops.width with h | h <;> simp only [h] at * <;> omega)
  have shape : layout ops.stride args.toStorage := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (by decide : (0x90000000 : Word) ≠ 0)
    · exact (by decide : (0x90000000 : Nat) % 4 = 0)
    · exact (by decide : (0x90000000 : Nat) + 12 ≤ 2 ^ 32)
    · exact (by decide : (4 : Word) ≠ 0)
    · exact (by decide : (4 : Nat) % 4 = 0)
    · change 4 + ops.stride * input.capacity.toNat ≤ 2 ^ 32
      omega
    · right; right; right
      change 4 + ops.stride * input.capacity.toNat ≤ 0x90000000
      omega
  refine ⟨args, 0x2000, 0x90001000, m, ⟨lenCap, cap⟩, ?_, ?_⟩
  · refine ⟨abiOK frame image.entry input, rfl, rfl, len, ⟨⟨shape, lenCap, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [syncMem]
      change WordAt memory 0x90000000 4 ∧ WordAt memory 0x90000004 input.capacity ∧
        WordAt memory 0x90000008 args.length
      have kept (byte : Nat) (above : 0x90000000 ≤ byte) : memory[byte]? = header[byte]? :=
        populateOutside _ _ _ _ _ (Or.inr (by omega))
      exact ⟨(((wordAtStore _ _ _).storeOther (Or.inl (by decide))).storeOther (Or.inl (by decide))).congr
          (fun byte low _ => kept byte low),
        ((wordAtStore _ _ _).storeOther (Or.inl (by decide))).congr (fun byte low _ => kept byte (by omega)),
        (wordAtStore _ _ _).congr (fun byte low _ => kept byte (by omega))⟩
    · intro i value selected
      rw [syncMem]
      exact populateAt _ _ _ _ _ _ selected
    · change 4 + ops.stride * input.capacity.toNat < 2 ^ 32
      omega
    · intro _
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact (by decide : (0x90000020 : Word) ≠ 0)
      · exact (by decide : (0x90000020 : Nat) % 4 = 0)
      · exact (by decide : (0x90000020 : Nat) + 12 ≤ 2 ^ 32)
      · exact Or.inr (Or.inr (Or.inr (by decide : (0x90000000 : Nat) + 12 ≤ 0x90000020)))
      · right; right; right
        change 4 + ops.stride * input.capacity.toNat ≤ 0x90000020
        omega
    · intro region member _ address width size _ inside
      have bounds := allOwned region member
      have fits : address + width ≤ 2 ^ 32 := by have := inside.2.2; rcases bounds with h | h <;> omega
      have small : width ≤ 4 := by simp at size; omega
      refine ⟨[wholeSpaceRegion], wholeSpaceRegion, systemFrame.pmaAt state, ?_, fun _ => rfl, fun _ => rfl⟩
      have logical : (BitVec.ofNat 32 address).toNat = address :=
        Nat.mod_eq_of_lt (by have := inside.1; omega)
      have matched := wholeSpaceMatches (BitVec.ofNat 32 address) width small (by simpa [logical])
      rwa [physical _ (by have := inside.1; omega)] at matched
  · have unowned : ∀ region ∈ BoundedVec.regions ops.stride indirect args, region.owned = false := by
      cases indirect <;> simp only [BoundedVec.regions] <;> repeat' split
      all_goals simp
    have allocations := MachineEntry.allocations_of_unowned (image := image) (machine := m) unowned
    refine ⟨?_, ⟨_, systemFrame.misaAt state, by decide⟩, by simp [constants], ?_, ?_,
      allocations.1, allocations.2⟩
    · apply systemFrame.callEntry state image.program 64
      · intro text member
        obtain ⟨low, high, aligned⟩ := codeBounds text member
        have loaded := witnessLoadedImage distinct system baseFrame.mem text member (by omega) aligned
        exact loaded.withMemory memory fun byte first last => by
          change memory[byte]? = code[byte]?
          rw [populateOutside _ _ _ _ _ (Or.inr (by omega))]
          exact (storeWordOutside _ _ _ _ (Or.inl (by omega))).trans
            ((storeWordOutside _ _ _ _ (Or.inl (by omega))).trans (storeWordOutside _ _ _ _ (Or.inl (by omega))))
      · exact distinct
      · rintro ⟨text, member, low, _⟩
        have bounds := (codeBounds text member).1
        change text.base.toNat ≤ 0x2000 at low
        omega
      · exact (by decide : (0x90001000 : Nat) % 16 = 0)
      · exact (by decide : (64 : Nat) ≤ 0x90001000)
      · rintro byte ⟨text, member, _, high⟩ inside
        have bounds := (codeBounds text member).2.1
        change 0 < 1 ∧ 0x90001000 - 64 ≤ byte ∧ byte + 1 ≤ 0x90001000 at inside
        omega
      · exact (by decide : (0x2000 : Word) &&& 0xfffffffe = 0x2000)
      · have ra : state.value 1 = 0x2000 := rfl
        rw [ra]
        exact (show getElem (0x2000#32) 1 (of_decide_eq_true rfl) = false by decide)
    · intro r member
      have bounds := reservedBounds r member
      exact Or.inr (Or.inr (Or.inl (by change r.start + r.size ≤ 0x90001000 - 64; omega)))
    · intro region member
      have bounds := allOwned region member
      refine ⟨by rcases bounds with h | h <;> omega, Or.inr (Or.inr (Or.inl ?_)), ?_⟩
      · change region.range.start + region.range.size ≤ 0x90001000 - 64
        rcases bounds with h | h <;> omega
      · intro _ r reserved
        have b := reservedBounds r reserved
        rcases bounds with h | h
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))

end Routines.BoundedVec
