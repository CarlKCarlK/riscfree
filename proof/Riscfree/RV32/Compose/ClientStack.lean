import Riscfree.RV32.Compose.CallSite
import Riscfree.RV32.Symbolic

namespace Riscfree.RV32.Compose

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

/-- Naturally aligned local word accesses within the caller's supplied stack. -/
def stackWordPolicy (sp : BitVec 32) (bytes : Nat) : AccessPolicy :=
  ⟨fun addr width => width = 4 ∧ addr % 4 = 0 ∧ (StackRange.below sp bytes).contains addr 4,
   fun addr width => width = 4 ∧ addr % 4 = 0 ∧ (StackRange.below sp bytes).contains addr 4⟩

theorem stackWordPolicy_refines (image : ExecutableImage) (regions : List CallerRegion)
    (sp : BitVec 32) (bytes : Nat) :
    (stackWordPolicy sp bytes).refines
      (callPolicy image (StackRange.below sp bytes) regions) := by
  refine ⟨?_, ?_⟩
  · rintro addr width ⟨rfl, _, inside⟩
    refine ⟨by decide, Or.inl fun byte lo hi => Or.inl ?_⟩
    exact ⟨Nat.one_pos, Nat.le_trans inside.2.1 lo, by have := inside.2.2; omega⟩
  · rintro addr width ⟨rfl, _, inside⟩
    exact ⟨by decide, Or.inl inside⟩

/-- A word of a stack range that the call entry makes accessible has the PMA
permission a word load or store needs. -/
private theorem stackWordPermission {range : StackRange} {machine : Machine}
    (accessible : StackAccessible range machine) {address : BitVec 32}
    (inside : range.contains address.toNat 4) (aligned : address.toNat % 4 = 0) (write : Bool) :
    WordPermission machine address write := by
  obtain ⟨regions, region, read, matched, readable, writable⟩ :=
    accessible address 4 (by decide) aligned inside
  refine ⟨regions, region, readReg_succ.mp read, matched, ?_, aligned⟩
  cases write
  · exact readable
  · exact writable

/-- Build a local instruction context from a caller entry, on a reached state
whose CSRs and main instruction bytes are preserved. The caller's
saved return address is supplied when synchronizing the symbolic snapshots. -/
theorem stackContextOf {image : ExecutableImage} {regions : List CallerRegion}
    {resume sp : BitVec 32} {machine m : Machine} {bytes : Nat}
    (entry : MachineEntry image resume sp bytes regions machine)
    (decodes : TableDecodes image.program.main)
    (uncompressedWords : ∀ i ∈ image.program.main, isRVC (i.1.extractLsb' 0 16) = false)
    (csrs : ∀ key, (∀ i : Fin 32, reg_of_fin i ≠ key) → key ≠ Register.PC →
      key ≠ Register.nextPC → m.regs.get? key = machine.regs.get? key)
    (textKept : ∀ byte, image.entry.toNat ≤ byte →
      byte < image.entry.toNat + 4 * image.program.main.length →
      m.mem[byte]? = machine.mem[byte]?) :
    WordContext ⟨image.entry, image.program.main⟩ (stackWordPolicy sp bytes) resume (withRa m resume) where
  mode := MachineMode.ofWithRa (entry.call.mode.toMachineState.transfer csrs)
    entry.call.mode.returnLow entry.call.mode.returnNext
  multiply := by
    obtain ⟨misa, read, ext⟩ := entry.multiply
    have kept : (withRa m resume).regs.get? Register.misa = some misa :=
      (withRaGetOther m resume (by decide)).trans
        ((csrs Register.misa (by decide) (by decide) (by decide)).trans (readReg_succ.mp read))
    exact ⟨misa, readReg_succ.mpr kept, ext⟩
  loaded := by
    have pmaSame : (withRa m resume).regs.get? Register.pma_regions =
        machine.regs.get? Register.pma_regions :=
      (withRaGetOther m resume (by decide)).trans
        (csrs Register.pma_regions (by decide) (by decide) (by decide))
    have orig := entry.call.loaded _ (image.program.mainMember image.entry)
    have sameMem : (⟨image.entry, image.program.main⟩ : LinkedImage).loaded { machine with mem := (withRa m resume).mem } :=
      orig.withMemory _ textKept
    exact sameMem.transfer pmaSame rfl
  decodeWords := decodes
  uncompressed := uncompressedWords
  stopOutside := entry.call.beforeResume (image.program.mainMember image.entry)
  readable := by
    rintro addr ⟨_, aligned, inside⟩
    obtain ⟨regions, region, pma, matched, rd, al⟩ :=
      stackWordPermission entry.call.stackAccessible inside aligned false
    have pmaSame := (withRaGetOther m resume (by decide)).trans
      (csrs Register.pma_regions (by decide) (by decide) (by decide))
    exact ⟨regions, region, pmaSame.trans pma, matched, rd, al⟩
  writable := by
    rintro addr ⟨_, aligned, inside⟩
    obtain ⟨regions, region, pma, matched, wr, al⟩ :=
      stackWordPermission entry.call.stackAccessible inside aligned true
    have pmaSame := (withRaGetOther m resume (by decide)).trans
      (csrs Register.pma_regions (by decide) (by decide) (by decide))
    exact ⟨regions, region, pmaSame.trans pma, matched, wr, al⟩
  immutable := by
    rintro addr ⟨_, _, inside⟩ byte lo hi
    have hOut := entry.call.textOutsideStack byte ⟨⟨image.entry, image.program.main⟩, image.program.mainMember image.entry, lo, hi⟩
    simp only [StackRange.below, StackRange.contains] at inside hOut
    omega

/-- An object within the parent stack can be passed as an owned allocation.
The separate call setup proof checks it against the child stack. -/
theorem StackSlot.localAlloc {loads guarded : List ByteRange} {sp : BitVec 32} {bytes : Nat}
    {range : ByteRange} {before entered : Machine}
    (slot : StackSlot loads sp bytes before) (covered : RangesCovered guarded loads)
    (inside : ByteRange.subrange range (StackSlot.byteRange sp bytes))
    (same : SamePma before entered) :
    AllocSlot guarded range entered := by
  have fits := slot.fits
  have top := sp.isLt
  have limit := inside.2
  simp only [StackSlot.byteRange] at limit
  refine ⟨by omega, ?_, ?_⟩
  · intro r member
    exact ByteRange.disjoint_rightSubrange
      (ByteRange.disjoint_of_covered covered slot.outsideLoads r member) inside
  · intro address width widths aligned member
    have bound : address < 2 ^ 32 := by
      have := member.1
      have := member.2.2
      omega
    have addrNat : (BitVec.ofNat 32 address).toNat = address := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    have phys : (BitVec.ofNat 32 address).setWidth 34 = BitVec.ofNat 34 address := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, addrNat, BitVec.toNat_ofNat]
    rw [← phys]
    have whole := ByteRange.contains_of_subrange inside member
    apply stackAccessible_ofPma slot.accessible same (BitVec.ofNat 32 address) width widths
    · rwa [addrNat]
    · simp only [StackRange.contains, StackRange.below, addrNat]
      simp only [ByteRange.contains, StackSlot.byteRange] at whole
      exact ⟨whole.1, whole.2.1, by omega⟩

/-- An object in the caller's local part of the frame is separate from a
callee's stack, regardless of the callee's stack requirement. -/
theorem localObject_disjoint_child {sp : BitVec 32} {localBytes childBytes : Nat}
    {object : ByteRange} (fits : localBytes + childBytes ≤ sp.toNat)
    (inside : ByteRange.subrange object (StackSlot.byteRange sp localBytes)) :
    object.disjoint (StackSlot.byteRange (sp - BitVec.ofNat 32 localBytes) childBytes) := by
  have bound := sp.isLt
  have localNat : (BitVec.ofNat 32 localBytes).toNat = localBytes := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have bottom : (sp - BitVec.ofNat 32 localBytes).toNat = sp.toNat - localBytes := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [localNat]; omega)), localNat]
  refine Or.inr (Or.inr (Or.inr ?_))
  simp only [StackSlot.byteRange, ByteRange.subrange] at inside ⊢
  rw [bottom, Nat.sub_add_cancel (by omega : childBytes ≤ sp.toNat - localBytes)]
  exact inside.1

end Riscfree.RV32.Compose
