import Routines.Popcount128.Recursion
import Routines.Popcount128.Nonvacuity
import Riscfree.RV32.Entry

/-!
# `popcount128` meets its approved statement

`Proof.callSpec` (in `Popcount128/Recursion.lean`) proves, by induction on the
remaining stack frames, that every activation of the linked code returns the
population count of its four words. This file turns a caller admitted by
`Spec` into such an activation with 129 frames of 32 bytes (4128 bytes, the
reviewed budget), and weakens the trace to the contract's access policy.
-/

namespace Routines.Popcount128.Proof

theorem wordOfBytes {memory : Riscfree.RV32.ByteMemory} {address : Nat} {byte0 byte1 byte2 byte3 : BitVec 8}
    (at0 : memory[address]? = some byte0) (at1 : memory[address + 1]? = some byte1)
    (at2 : memory[address + 2]? = some byte2) (at3 : memory[address + 3]? = some byte3) :
    Riscfree.RV32.WordAt memory address (byte3 ++ byte2 ++ byte1 ++ byte0) := by
  intro byte
  fin_cases byte <;>
    · dsimp only
      first
      | rw [Nat.add_zero, at0] | rw [at1] | rw [at2] | rw [at3]
      congr 1
      ext i hi
      simp only [BitVec.getElem_extractLsb']
      rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
      first
      | rw [if_pos (by omega), BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega
      | rw [if_neg (by omega), if_pos (by omega), BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega
      | rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), BitVec.getLsbD_eq_getElem (by omega)]
        congr 1; omega
      | rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), BitVec.getLsbD_eq_getElem (by omega)]
        congr 1; omega

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Concrete

theorem presentRead {machine : Machine} (present : IntegerRegistersPresent machine) (index : Fin 32)
    (nonzero : index ≠ 0) : ∃ value, read_xreg index machine = .ok value machine := by
  obtain ⟨number, bound⟩ := index
  cases number with
  | zero => exact (nonzero rfl).elim
  | succ number =>
    obtain ⟨stored, read⟩ := present ⟨number + 1, bound⟩ nonzero
    refine ⟨(register_type_reg_of_fin_equiv ⟨number + 1, bound⟩) ▸ stored, readXReg_succ.mpr ?_⟩
    rw [read]
    rw [eqRec_eq_cast, eqRec_eq_cast, cast_cast, cast_eq]

theorem readAgree {first second : Machine} {index : Fin 32} (nonzero : index ≠ 0) {value : BitVec 32}
    (firstRead : read_xreg index first = .ok value first)
    (secondRead : read_xreg index second = .ok value second) :
    first.regs.get? (reg_of_fin index) = second.regs.get? (reg_of_fin index) := by
  obtain ⟨number, bound⟩ := index
  cases number with
  | zero => exact (nonzero rfl).elim
  | succ number => rw [readXReg_succ.mp firstRead, readXReg_succ.mp secondRead]

theorem linkAligned (link : BitVec 32) (low : link &&& 0xfffffffe = link) (next : link[1] = false) :
    link.toNat % 4 = 0 := by
  have first : link[0] = false := by rw [← low]; simp
  rw [BitVec.getElem_eq_testBit_toNat] at first next
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow] at first next
  omega



/-- The four input words in the order the recursion reads them. -/
def argumentWords (args : Arguments) : Fin 4 → BitVec 32
  | 0 => args.words args.pointer
  | 1 => args.words (args.pointer + 4)
  | 2 => args.words (args.pointer + 8)
  | 3 => args.words (args.pointer + 12)

theorem bitsArgument (args : Arguments) :
    bitsOf (argumentWords args) = inputBits args.words args.pointer := rfl

theorem inputMember {input : BitVec 32} (fits : input.toNat + 16 < 2 ^ 32) {k : Nat} (small : k < 4) :
    ∃ address ∈ inputAddresses input, address.toNat = input.toNat + 4 * k := by
  interval_cases k
  · exact ⟨input, by simp [inputAddresses], rfl⟩
  · exact ⟨input + 4, by simp [inputAddresses], by rw [BitVec.toNat_add]; simp; omega⟩
  · exact ⟨input + 8, by simp [inputAddresses], by rw [BitVec.toNat_add]; simp; omega⟩
  · exact ⟨input + 12, by simp [inputAddresses], by rw [BitVec.toNat_add]; simp; omega⟩

theorem inputWordAt {machine : Machine} {input : BitVec 32} {memory : BitVec 32 → BitVec 32}
    (words : InputWords machine input memory) {address : BitVec 32}
    (member : address ∈ inputAddresses input) :
    WordAt machine.mem address.toNat (memory address) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, at0, at1, at2, at3, value⟩ := words address member
  rw [value]
  exact wordOfBytes at0 at1 at2 at3

theorem inputPermission {machine : Machine} {input : BitVec 32} {memory : BitVec 32 → BitVec 32}
    (words : InputWords machine input memory) {address : BitVec 32}
    (member : address ∈ inputAddresses input) : WordPermission machine address false := by
  obtain ⟨regions, region, _, _, _, _, read, matched, readable, aligned, _⟩ := words address member
  exact ⟨regions, region, readReg_succ.mp read, matched, readable, aligned⟩

theorem clobberedIndex : ∀ index : Fin 32, index ≠ 0 → reg_of_fin index ∉ CallClobbered →
    index ∉ ([1, 10, 11, 12, 13, 14, 15] : List (Fin 32)) := by
  decide


theorem readUnique {machine : Machine} {index : Fin 32} {first second : BitVec 32}
    (firstRead : read_xreg index machine = .ok first machine)
    (secondRead : read_xreg index machine = .ok second machine) : first = second := by
  rw [firstRead] at secondRead
  injection secondRead

theorem textMember (image : LinkedImage) (member : image ∈ [text]) :
    image = ⟨linkedImage.entry, linkedImage.program.main⟩ := by
  simpa using member

set_option maxHeartbeats 4000000 in
theorem correct : CorrectCall Spec linkedImage 4128 := by
  intro args bits resume sp machine ⟨_, ⟨x10, words, _, pointerFits, bitsEq⟩, entry⟩
  have call := entry.call
  have present : ∀ index : Fin 32, ∃ value : BitVec 32,
      index ≠ 0 → read_xreg index machine = .ok value machine := by
    intro index
    by_cases zero : index = 0
    · exact ⟨0, fun nonzero => (nonzero zero).elim⟩
    · obtain ⟨value, read⟩ := presentRead call.registers index zero
      exact ⟨value, fun _ => read⟩
  choose value reads using present
  have value1 : value 1 = resume :=
    readUnique (reads 1 (by decide)) (call.mode.ra : read_xreg 1 machine = .ok resume machine)
  have value2 : value 2 = sp :=
    readUnique (reads 2 (by decide)) (readReg_succ.mpr call.sp : read_xreg 2 machine = .ok sp machine)
  have value10 : value 10 = args.pointer :=
    readUnique (reads 10 (by decide))
      (readReg_succ.mpr x10 : read_xreg 10 machine = .ok args.pointer machine)
  have fitsStack := call.stackFits
  have main := Program.mainMember linkedImage.program linkedImage.entry
  have pointerWord := words args.pointer (by simp [inputAddresses])
  obtain ⟨_, _, _, _, _, _, _, _, _, pointerAligned, _⟩ := pointerWord
  have outside : ∀ byte, text.base.toNat ≤ byte → byte < text.base.toNat + 4 * text.code.length →
      byte < sp.toNat - 4128 ∨ sp.toNat ≤ byte := by
    intro byte low high
    have apart := call.textOutsideStack byte ⟨_, main, low, high⟩
    by_contra inside
    exact apart ⟨by decide, by show sp.toNat - 4128 ≤ byte; omega, by show byte + 1 ≤ sp.toNat; omega⟩
  have context : WordContext text (framePolicy (StackRange.below sp 4128) args.pointer) resume machine :=
    { mode := call.mode
      multiply := entry.multiply
      loaded := call.loaded _ main
      decodeWords := linkedWordsDecode
      uncompressed := by decide
      stopOutside := fun index => call.beforeResume main index
      readable := by
        intro address allowed
        rcases allowed with ⟨_, aligned, inside | ⟨k, small, located⟩⟩ | ⟨wide, _⟩
        · obtain ⟨regions, region, read, matched, readable, _⟩ :=
            call.stackAccessible address 4 (by decide) aligned inside
          exact ⟨regions, region, readReg_succ.mp read, matched, readable, aligned⟩
        · obtain ⟨element, member, value⟩ := inputMember (by omega) small
          have same : address = element := BitVec.eq_of_toNat_eq (by omega)
          subst same
          exact inputPermission words member
        · exact absurd wide (by decide)
      writable := by
        intro address ⟨shape, inside⟩
        have aligned : address.toNat % 4 = 0 := by
          rcases shape with ⟨_, aligned⟩ | wide
          · exact aligned
          · exact absurd wide (by decide)
        obtain ⟨regions, region, read, matched, _, writable⟩ :=
          call.stackAccessible address 4 (by decide) aligned inside
        exact ⟨regions, region, readReg_succ.mp read, matched, writable, aligned⟩
      immutable := by
        intro address ⟨_, inside⟩ byte low high
        have := outside byte low high
        obtain ⟨_, below, above⟩ := inside
        change sp.toNat - 4128 ≤ address at below
        change address + 4 ≤ sp.toNat at above
        omega }
  have owned : ∀ k < 4, (args.pointer.toNat + 4 * k + 4 ≤ sp.toNat - 4128 ∨ sp.toNat ≤ args.pointer.toNat + 4 * k) := by
    intro k small
    obtain ⟨element, member, located⟩ := inputMember pointerFits small
    have apart := (entry.callerOwned ⟨⟨element.toNat, 4⟩, true, false, false⟩
      (List.mem_map_of_mem (f := fun address : BitVec 32 => (⟨⟨address.toNat, 4⟩, true, false, false⟩ : CallerRegion)) member)).2.1
    unfold ByteRange.disjoint at apart
    simp only at apart
    omega
  have frameEntry : Entry (StackRange.below sp 4128) args.pointer resume machine value (argumentWords args) 129 :=
    { context := context
      bytes := by
        intro address inside
        obtain ⟨regions, region, read, matched, readable, writable⟩ :=
          call.stackAccessible address 1 (by decide) (Nat.mod_one _) inside
        exact ⟨⟨regions, region, readReg_succ.mp read, matched, writable⟩,
          ⟨regions, region, readReg_succ.mp read, matched, readable⟩⟩
      link := by rw [value1]; exact linkAligned resume call.mode.returnLow call.mode.returnNext
      aligned := by rw [value2]; exact call.stackAligned
      deep := by decide
      room := by rw [value2]; show sp.toNat - 4128 + 32 * 129 ≤ sp.toNat; omega
      top := by rw [value2]; exact Nat.le_refl _
      inputFits := by rw [value10]; omega
      readable := by
        intro k small
        rw [value10]
        exact Or.inl ⟨rfl, by omega, Or.inr ⟨k, small, rfl⟩⟩
      apart := by
        rw [value2, value10]
        have o0 := owned 0 (by decide)
        have o1 := owned 1 (by decide)
        have o2 := owned 2 (by decide)
        have o3 := owned 3 (by decide)
        omega
      word := by
        intro k
        rw [value10]
        fin_cases k
        · exact inputWordAt words (by simp [inputAddresses])
        · have word := inputWordAt words (address := args.pointer + 4) (by simp [inputAddresses])
          have located : (args.pointer + 4).toNat = args.pointer.toNat + 4 * 1 := by
            rw [BitVec.toNat_add]; simp; omega
          rw [located] at word
          exact word
        · have word := inputWordAt words (address := args.pointer + 8) (by simp [inputAddresses])
          have located : (args.pointer + 8).toNat = args.pointer.toNat + 4 * 2 := by
            rw [BitVec.toNat_add]; simp; omega
          rw [located] at word
          exact word
        · have word := inputWordAt words (address := args.pointer + 12) (by simp [inputAddresses])
          have located : (args.pointer + 12).toNat = args.pointer.toNat + 4 * 3 := by
            rw [BitVec.toNat_add]; simp; omega
          rw [located] at word
          exact word
      textApart := outside }
  obtain ⟨count, memory, final, positive, trace, finalPC, final10, finalSaved, _⟩ :=
    callSpec 128 machine value (argumentWords args) frameEntry (bitsOf _).isLt
  have nonzeroOf : ∀ index ∈ tracked Snapshot, index ≠ 0 := fun index member zero =>
    RegisterView.nonzero (Snapshot := Snapshot) (zero ▸ member)
  have entered : sync text.base machine (⟨0, value⟩ : Snapshot) = machine :=
    syncSelf text.base machine (⟨0, value⟩ : Snapshot)
      (fun index member => reads index (nonzeroOf index member))
      (by rw [show text.base + RegisterView.pc (⟨0, value⟩ : Snapshot) = linkedImage.entry from rfl]; exact call.pc)
      (by rw [show text.base + RegisterView.pc (⟨0, value⟩ : Snapshot) = linkedImage.entry from rfl]
          exact call.nextPC)
  rw [entered] at trace
  have returned : text.base + RegisterView.pc final = resume := by
    show text.base + final.pc = resume
    rw [finalPC, value1, BitVec.add_comm, BitVec.sub_add_cancel]
  refine ⟨count, _, ⟨positive, trace.weaken (fun image member => ?_) ⟨Nat.le_refl _, Nat.le_refl _⟩
      ⟨?_, ?_⟩ (fun image member index => ?_), ?_, ?_, ?_⟩, ?_⟩
  · rw [textMember image member]; exact main
  · intro address width allowed
    rcases allowed with ⟨wide, _, inside | ⟨k, small, located⟩⟩ | ⟨wide, inside⟩
    · subst wide
      refine ⟨by decide, Or.inl fun byte low high => Or.inl ?_⟩
      obtain ⟨_, below, above⟩ := inside
      exact ⟨by decide, by omega, by omega⟩
    · subst wide
      refine ⟨by decide, Or.inl fun byte low high => Or.inr ?_⟩
      obtain ⟨element, member, elementAt⟩ := inputMember pointerFits small
      refine ⟨⟨⟨element.toNat, 4⟩, true, false, false⟩,
        List.mem_map_of_mem (f := fun address : BitVec 32 => (⟨⟨address.toNat, 4⟩, true, false, false⟩ : CallerRegion))
          member, rfl, by decide, ?_, ?_⟩
      · show element.toNat ≤ byte; omega
      · show byte + 1 ≤ element.toNat + 4; omega
    · subst wide
      refine ⟨by decide, Or.inl fun byte low high => Or.inl ?_⟩
      obtain ⟨_, below, above⟩ := inside
      exact ⟨by decide, by omega, by omega⟩
  · intro address width ⟨shape, inside⟩
    refine ⟨?_, Or.inl inside⟩
    rcases shape with ⟨wide, _⟩ | wide <;> rw [wide] <;> decide
  · have same := textMember image member
    subst same
    exact call.beforeResume main index
  · rw [← returned]; exact readReg_succ.mp (syncReadPC final)
  · rw [← returned]
    simp only [sync]
    rw [readUnchanged _ _ (by decide), writeReg_get_same]
  · intro register saved
    by_cases trackedRegister : ∃ index ∈ tracked Snapshot, reg_of_fin index = register
    · obtain ⟨index, member, same⟩ := trackedRegister
      subst same
      have nonzero := nonzeroOf index member
      have kept := finalSaved index (clobberedIndex index nonzero saved)
      exact readAgree nonzero (by rw [← kept]; exact syncRead final member) (reads index nonzero)
    · rw [syncFrame final register (by rintro rfl; exact saved (by decide))
        (by rintro rfl; exact saved (by decide))
        (fun index member same => trackedRegister ⟨index, member, same⟩)]
  · show (sync text.base { machine with mem := memory } final).regs.get? Register.x10 = _
    rw [← bitsEq, ← bitsArgument, ← final10]
    exact readReg_succ.mp (syncRead final (index := 10) (by decide))

end Routines.Popcount128.Proof

namespace Routines.Popcount128

open Riscfree.RV32

theorem popcount128SailCorrect : VerifiedCall Spec linkedImage 4128 where
  budget := by decide
  boundedBudget := by decide
  correct := Proof.correct
  inhabited := ⟨0, trivial⟩
  coverage := Witness.coversEveryInput

end Routines.Popcount128
