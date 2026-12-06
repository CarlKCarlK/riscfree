import Routines.Popcount128.Code
import Routines.Popcount128.Spec
import Riscfree.RV32.ConcreteContract

/-!
# Nonvacuity of the `popcount128` statement

For every 128-bit input, `machine bits` is a concrete caller at the checked
entry: the linked code at `0x800004a8`, the four input words at `0x1000`
with `a0` pointing to them, `ra = 0x2000` and `sp = 0x5000` with the reviewed
4128 bytes of stack below it. `coversEveryInput` shows each such caller is
admissible, so the domain is covered, including the zero input (which returns
immediately) and every nonzero input (which recurses).
-/

namespace Routines.Popcount128.Witness

/-- The `k`-th 32-bit word of a 128-bit value, the first least significant. -/
def word (bits : BitVec 128) (k : Nat) : BitVec 32 := bits.extractLsb' (32 * k) 32

theorem rejoin (bits : BitVec 128) :
    (word bits 3 ++ word bits 2 ++ word bits 1 ++ word bits 0 : BitVec 128) = bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  simp only [word, BitVec.getLsbD_extractLsb']
  by_cases a : i < 32
  · rw [if_pos a, decide_eq_true a, Bool.true_and, show 32 * 0 + i = i by omega]
  rw [if_neg a]
  by_cases b : i - 32 < 32
  · rw [if_pos b, decide_eq_true b, Bool.true_and, show 32 * 1 + (i - 32) = i by omega]
  rw [if_neg b]
  by_cases c : i - 32 - 32 < 32
  · rw [if_pos c, decide_eq_true c, Bool.true_and, show 32 * 2 + (i - 32 - 32) = i by omega]
  rw [if_neg c]
  have d : i - 32 - 32 - 32 < 32 := by omega
  rw [decide_eq_true d, Bool.true_and, show 32 * 3 + (i - 32 - 32 - 32) = i by omega]

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Concrete

/-- The input words at `0x1000`. -/
def data (bits : BitVec 128) : List (Nat × BitVec 32) :=
  [(0x1000, word bits 0), (0x1004, word bits 1), (0x1008, word bits 2), (0x100c, word bits 3)]

def frame (bits : BitVec 128) : Machine := Riscfree.RV32.Witness.machine instructions (data bits) [] entryAddress

/-- Enter at `popcount128` with `ra = 0x2000`, `sp = 0x5000` and `a0 = 0x1000`. -/
def snapshot : Snapshot :=
  ⟨entryAddress, fun index =>
    if index = 1 then Riscfree.RV32.Witness.returnTo else if index = 2 then 0x5000 else
      if index = 10 then 0x1000 else 0⟩

def machine (bits : BitVec 128) : Machine := sync 0 (frame bits) snapshot

def arguments (bits : BitVec 128) : Arguments :=
  ⟨0x1000, fun address =>
    if address = 0x1000 then word bits 0 else if address = 0x1004 then word bits 1 else
      if address = 0x1008 then word bits 2 else word bits 3⟩

theorem system (bits : BitVec 128) : System (frame bits) := witnessSystem _ _ _

theorem valid : Riscfree.RV32.Witness.Valid [] := by intro entry member; cases member

theorem entry (bits : BitVec 128) :
    MachineEntry linkedImage Riscfree.RV32.Witness.returnTo 0x5000 4128 (callerRegions (arguments bits))
      (machine bits) := by
  -- The input words are read grants; no region is an owned allocation.
  have unowned : ∀ region ∈ callerRegions (arguments bits), region.owned = false := by
    simp [callerRegions]
  have allocations := MachineEntry.allocations_of_unowned (image := linkedImage)
    (machine := machine bits) unowned
  refine ⟨?_, ⟨Riscfree.RV32.Witness.misaValue, (system bits).misaAt _, by decide⟩,
    (fun _ member => by cases member), ?_, ?_, allocations.1, allocations.2⟩
  apply (system bits).callEntry snapshot linkedImage.program 4128
  · intro image member
    simp only [Program.images, linkedImage, program, List.map_nil, List.mem_singleton] at member
    subst member
    exact Riscfree.RV32.Witness.image instructions (data bits) valid (by decide) (by decide)
  · simp [Program.Disjoint, Program.images, linkedImage, program]
  · rintro ⟨image, member, low, high⟩
    simp only [Program.images, linkedImage, program, List.map_nil, List.mem_singleton] at member
    subst member
    revert low high
    decide
  · decide
  · decide
  · rintro address ⟨image, member, low, _⟩ ⟨_, _, above⟩
    simp only [Program.images, linkedImage, program, List.map_nil, List.mem_singleton] at member
    subst member
    change entryAddress.toNat ≤ address at low
    change address + 1 ≤ (0x5000 : BitVec 32).toNat at above
    have : entryAddress.toNat = 0x800004a8 := rfl
    have : (0x5000 : BitVec 32).toNat = 0x5000 := rfl
    omega
  · decide
  · decide
  · intro reserved member
    simp only [linkedImage, reservedLoadRanges, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl <;> simp [ByteRange.disjoint]
  · intro region member
    simp only [callerRegions, inputAddresses, arguments, List.map_cons, List.map_nil, List.mem_cons,
      List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> simp [ByteRange.disjoint]

theorem inputWord (bits : BitVec 128) (address value : BitVec 32) (aligned : address.toNat % 4 = 0)
    (fits : address.toNat + 4 ≤ 2 ^ 32)
    (outside : address.toNat + 4 ≤ entryAddress.toNat ∨
      entryAddress.toNat + 4 * instructions.length ≤ address.toNat)
    (first : (data bits).find? (fun entry => entry.1 / 4 = address.toNat / 4) = some (address.toNat, value))
    (stored : (arguments bits).words address = value) :
    ∃ regions region byte0 byte1 byte2 byte3,
      Sail.readReg Register.pma_regions (machine bits) = .ok regions (machine bits) ∧
      matching_pma regions (.Physaddr (address.setWidth 34)) 4 = some region ∧
      region.attributes.readable = true ∧ address.toNat % 4 = 0 ∧
      (machine bits).mem[address.toNat]? = some byte0 ∧ (machine bits).mem[address.toNat + 1]? = some byte1 ∧
      (machine bits).mem[address.toNat + 2]? = some byte2 ∧ (machine bits).mem[address.toNat + 3]? = some byte3 ∧
      (arguments bits).words address = byte3 ++ byte2 ++ byte1 ++ byte0 := by
  obtain ⟨regions, region, byte0, byte1, byte2, byte3, read, matched, readable, aligned', at0, at1, at2, at3,
    joined⟩ := Riscfree.RV32.Witness.ramWord (base := entryAddress) (arguments := []) instructions (data bits)
      valid address value aligned fits outside first
  have memory : (machine bits).mem =
      (Riscfree.RV32.Witness.machine instructions (data bits) [] entryAddress).mem := syncMem _
  rw [memory]
  exact ⟨regions, region, byte0, byte1, byte2, byte3,
    syncReadFrame snapshot _ (by decide) (by decide) (by decide) read, matched, readable, aligned', at0, at1, at2,
    at3, stored.trans joined⟩

theorem bind (bits : BitVec 128) : Spec.bind (machine bits) (arguments bits) bits := by
  have a0 := readReg_succ.mp (syncRead (base := 0) (frame := frame bits) snapshot (index := 10) (by decide))
  rw [show RegisterView.value snapshot 10 = (0x1000 : BitVec 32) by decide] at a0
  refine ⟨a0, ?_, show (0x1000 : BitVec 32) ≠ 0 by decide,
    show (0x1000 : BitVec 32).toNat + 16 < 2 ^ 32 by decide, ?_⟩
  · intro address member
    simp only [inputAddresses, arguments, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact inputWord bits _ (word bits 0) (by decide) (by decide) (by decide)
        (by simp [data]) (by simp [arguments])
    · exact inputWord bits _ (word bits 1) (by decide) (by decide) (by decide)
        (by simp [data]) (by simp [arguments])
    · exact inputWord bits _ (word bits 2) (by decide) (by decide) (by decide)
        (by simp [data]) (by simp [arguments])
    · exact inputWord bits _ (word bits 3) (by decide) (by decide) (by decide)
        (by simp [data]) (by simp [arguments])
  · exact rejoin bits

theorem coversEveryInput : CoversDomain Spec linkedImage 4128 :=
  fun bits _ => ⟨arguments bits, Riscfree.RV32.Witness.returnTo, 0x5000, machine bits,
    trivial, bind bits, entry bits⟩

end Routines.Popcount128.Witness
