import Routines.Popcount128.Spec
import Routines.Popcount128.Code
import Riscfree.RV32.Witness

/-!
# The premises of `popcount128`'s theorem can all hold

The correctness clause of `Popcount128.Spec` is conditional. For every input
this module constructs a concrete call that is `Admissible` for the checked
image with any stack of up to 4096 bytes. With no stack it is the certificate's
coverage clause; with the reviewed budget it shows that
`VerifiedCall.forBudget` applies.
-/

namespace Routines.Popcount128.Nonvacuity

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Witness

-- The four input words lie at `inputBase`, after the code at the checked entry.
def inputBase : BitVec 32 := 0x3000

def stackTop : BitVec 32 := 0x5000

def data (w0 w1 w2 w3 : BitVec 32) : List (Nat × BitVec 32) :=
  [(0x3000, w0), (0x3004, w1), (0x3008, w2), (0x300c, w3)]

def memoryOf (w0 w1 w2 w3 : BitVec 32) (address : BitVec 32) : BitVec 32 :=
  if address = inputBase then w0
  else if address = inputBase + 4 then w1
  else if address = inputBase + 8 then w2
  else w3

-- The return register is in the witness system state. Initialize every other
-- integer register here, with a0 pointing at the input words.
def arguments : List Assignment :=
  [⟨.x10, inputBase⟩, ⟨.x2, stackTop⟩, ⟨.x3, 0⟩, ⟨.x4, 0⟩, ⟨.x5, 0⟩, ⟨.x6, 0⟩,
   ⟨.x7, 0⟩, ⟨.x8, 0⟩, ⟨.x9, 0⟩, ⟨.x11, 0⟩, ⟨.x12, 0⟩, ⟨.x13, 0⟩,
   ⟨.x14, 0⟩, ⟨.x15, 0⟩, ⟨.x16, 0⟩, ⟨.x17, 0⟩, ⟨.x18, 0⟩, ⟨.x19, 0⟩,
   ⟨.x20, 0⟩, ⟨.x21, 0⟩, ⟨.x22, 0⟩, ⟨.x23, 0⟩, ⟨.x24, 0⟩, ⟨.x25, 0⟩,
   ⟨.x26, 0⟩, ⟨.x27, 0⟩, ⟨.x28, 0⟩, ⟨.x29, 0⟩, ⟨.x30, 0⟩, ⟨.x31, 0⟩]

def witness (w0 w1 w2 w3 : BitVec 32) : Machine :=
  machine instructions (data w0 w1 w2 w3) arguments linkedImage.entry

theorem argumentsValid : Valid arguments := by
  simp [Valid, arguments, systemKeys]

set_option maxHeartbeats 1000000 in
theorem registersStored (w0 w1 w2 w3 : BitVec 32) :
    IntegerRegistersPresent (witness w0 w1 w2 w3) := by
  intro index nonzero
  fin_cases index
  · exact (nonzero rfl).elim
  · exact ⟨returnTo, readReg_succ.mp (systemRead _ _ argumentsValid (by decide)
      (by simp [reg_of_fin, system, Std.ExtDHashMap.get?_insert]))⟩
  · exact ⟨_, argumentRead (arguments.take 1) (arguments.drop 2) ⟨.x2, stackTop⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 2) (arguments.drop 3) ⟨.x3, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 3) (arguments.drop 4) ⟨.x4, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 4) (arguments.drop 5) ⟨.x5, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 5) (arguments.drop 6) ⟨.x6, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 6) (arguments.drop 7) ⟨.x7, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 7) (arguments.drop 8) ⟨.x8, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 8) (arguments.drop 9) ⟨.x9, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 0) (arguments.drop 1) ⟨.x10, inputBase⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 9) (arguments.drop 10) ⟨.x11, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 10) (arguments.drop 11) ⟨.x12, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 11) (arguments.drop 12) ⟨.x13, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 12) (arguments.drop 13) ⟨.x14, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 13) (arguments.drop 14) ⟨.x15, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 14) (arguments.drop 15) ⟨.x16, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 15) (arguments.drop 16) ⟨.x17, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 16) (arguments.drop 17) ⟨.x18, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 17) (arguments.drop 18) ⟨.x19, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 18) (arguments.drop 19) ⟨.x20, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 19) (arguments.drop 20) ⟨.x21, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 20) (arguments.drop 21) ⟨.x22, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 21) (arguments.drop 22) ⟨.x23, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 22) (arguments.drop 23) ⟨.x24, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 23) (arguments.drop 24) ⟨.x25, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 24) (arguments.drop 25) ⟨.x26, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 25) (arguments.drop 26) ⟨.x27, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 26) (arguments.drop 27) ⟨.x28, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 27) (arguments.drop 28) ⟨.x29, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 28) (arguments.drop 29) ⟨.x30, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩
  · exact ⟨_, argumentRead (arguments.take 29) (arguments.drop 30) ⟨.x31, 0⟩
      (by simp [arguments]) _ _ linkedImage.entry⟩

theorem callEntry (stackBytes : Nat) (smallStack : stackBytes ≤ 0x1000)
    (w0 w1 w2 w3 : BitVec 32) :
    CallEntry program linkedImage.entry returnTo stackTop stackBytes (witness w0 w1 w2 w3) where
  pc := pcRead _ _ argumentsValid
  nextPC := nextPCRead _ _ argumentsValid
  mode := mode _ _ argumentsValid
  registers := registersStored w0 w1 w2 w3
  loaded := by
    intro loadedImage member
    simp only [Program.images, program, List.map_nil, List.mem_singleton] at member
    subst member
    exact image _ _ argumentsValid (by decide)
  disjoint := by simp [Program.Disjoint, Program.images, program]
  resumeOutside := by
    rintro ⟨textImage, member, inside⟩
    simp only [Program.images, program, List.map_nil, List.mem_singleton] at member
    subst member
    change 0x800004a8 ≤ 0x2000 ∧ _ at inside
    omega
  sp := argumentRead (arguments.take 1) (arguments.drop 2) ⟨.x2, stackTop⟩
    (by simp [arguments]) _ _ linkedImage.entry
  stackAligned := by decide
  stackFits := by change stackBytes ≤ 0x5000; omega
  stackAccessible := by
    intro address width supported _ inside
    refine ⟨[wholeSpaceRegion], wholeSpaceRegion,
      systemRead _ _ argumentsValid (by decide) (by simp [system]), ?_, rfl, rfl⟩
    have smallWidth : width ≤ 4 := by simp at supported; omega
    have top : stackTop.toNat = 0x5000 := rfl
    simp only [StackRange.below, StackRange.contains] at inside
    exact wholeSpaceMatches address width smallWidth (by omega)
  textOutsideStack := by
    rintro address ⟨textImage, member, inCode⟩ inside
    simp only [Program.images, program, List.map_nil, List.mem_singleton] at member
    subst member
    change 0x800004a8 ≤ address ∧ _ at inCode
    change 0 < 1 ∧ 0x5000 - stackBytes ≤ address ∧ address + 1 ≤ 0x5000 at inside
    omega

theorem argument (w0 w1 w2 w3 : BitVec 32) :
    (witness w0 w1 w2 w3).regs.get? Register.x10 = some inputBase :=
  argumentRead [] (arguments.drop 1) ⟨Register.x10, inputBase⟩ (by simp [arguments]) _ _ linkedImage.entry

theorem words (w0 w1 w2 w3 : BitVec 32) :
    InputWords (witness w0 w1 w2 w3) inputBase (memoryOf w0 w1 w2 w3) := by
  intro address member
  simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · rw [show memoryOf w0 w1 w2 w3 inputBase = w0 by simp [memoryOf]]
    exact ramWord instructions (data w0 w1 w2 w3) argumentsValid inputBase w0
      (by decide) (by decide) (by decide) (by simp [data, inputBase])
  · rw [show memoryOf w0 w1 w2 w3 (inputBase + 4) = w1 by simp [memoryOf, inputBase]]
    exact ramWord instructions (data w0 w1 w2 w3) argumentsValid (inputBase + 4) w1
      (by decide) (by decide) (by decide) (by simp [data, inputBase])
  · rw [show memoryOf w0 w1 w2 w3 (inputBase + 8) = w2 by simp [memoryOf, inputBase]]
    exact ramWord instructions (data w0 w1 w2 w3) argumentsValid (inputBase + 8) w2
      (by decide) (by decide) (by decide) (by simp [data, inputBase])
  · rw [show memoryOf w0 w1 w2 w3 (inputBase + 12) = w3 by simp [memoryOf, inputBase]]
    exact ramWord instructions (data w0 w1 w2 w3) argumentsValid (inputBase + 12) w3
      (by decide) (by decide) (by decide) (by simp [data, inputBase])
theorem multiply (w0 w1 w2 w3 : BitVec 32) :
    ∃ misa, Sail.readReg Register.misa (witness w0 w1 w2 w3) = .ok misa (witness w0 w1 w2 w3) ∧
      _get_Misa_M misa = 1#1 :=
  ⟨misaValue,
    systemRead instructions (data w0 w1 w2 w3) argumentsValid (by decide)
      (by simp [system, Std.ExtDHashMap.get?_insert]),
    by decide⟩

-- Split an arbitrary 128-bit value into the words at the four input addresses.
-- The stack `[0x5000 - stackBytes, 0x5000)` lies above the input words and
-- below every reserved load range of the image.
theorem admissible (stackBytes : Nat) (smallStack : stackBytes ≤ 0x1000) (bits : BitVec 128) :
    ∃ args resume sp machine, Admissible Spec linkedImage stackBytes args bits resume sp machine := by
  let word0 := bits.extractLsb' 0 32
  let word1 := bits.extractLsb' 32 32
  let word2 := bits.extractLsb' 64 32
  let word3 := bits.extractLsb' 96 32
  let args : Arguments := ⟨inputBase, memoryOf word0 word1 word2 word3⟩
  have top : stackTop.toNat = 0x5000 := rfl
  -- The input words are read grants; no region is an owned allocation.
  have unowned : ∀ region ∈ Spec.regions args, region.owned = false := by
    simp [Spec, callerRegions]
  have allocations := MachineEntry.allocations_of_unowned (image := linkedImage)
    (machine := witness word0 word1 word2 word3) unowned
  refine ⟨args, returnTo, stackTop, witness word0 word1 word2 word3,
    trivial, ⟨argument word0 word1 word2 word3, words word0 word1 word2 word3,
      show inputBase ≠ 0 by decide, show inputBase.toNat + 16 < 2 ^ 32 by decide, ?_⟩,
    ⟨callEntry stackBytes smallStack word0 word1 word2 word3, multiply word0 word1 word2 word3,
      ?_, ?_, ?_, allocations.1, allocations.2⟩⟩
  rotate_left
  · simp [linkedImage]
  · intro reserved member
    simp only [linkedImage, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp only [ByteRange.disjoint, top] <;> omega
  · intro region member
    simp only [Spec, callerRegions, List.mem_map] at member
    rcases member with ⟨address, member, rfl⟩
    change address ∈ inputAddresses inputBase at member
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    have below : address.toNat ≤ 0x300c := by
      rcases member with rfl | rfl | rfl | rfl <;> decide
    refine ⟨?_, ?_, fun impossible => Bool.noConfusion impossible⟩
    · change address.toNat + 4 ≤ 2 ^ 32
      omega
    · simp only [ByteRange.disjoint, top]
      omega
  change inputBits (memoryOf word0 word1 word2 word3) inputBase = bits
  have address1 : inputBase + 4 ≠ inputBase := by decide
  have address2 : inputBase + 8 ≠ inputBase ∧ inputBase + 8 ≠ inputBase + 4 := by decide
  have address3 : inputBase + 12 ≠ inputBase ∧ inputBase + 12 ≠ inputBase + 4 ∧
      inputBase + 12 ≠ inputBase + 8 := by decide
  simp only [inputBits, memoryOf, address1, address2.1, address2.2, address3.1, address3.2.1,
    address3.2.2, ↓reduceIte, word0, word1, word2, word3]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 96 = 64 + 32),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 64 = 32 + 32),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 0 + 32)]
  simp

theorem coversEveryInput : CoversDomain Spec linkedImage 0 :=
  fun bits _ => admissible 0 (by decide) bits

end Routines.Popcount128.Nonvacuity
