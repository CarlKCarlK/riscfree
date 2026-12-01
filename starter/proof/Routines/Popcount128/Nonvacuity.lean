import Routines.Popcount128
import Riscfree.RV32.Witness

/-!
# The premises of `popcount128`'s theorem can all hold

`Popcount128.Spec` is conditional, so it would be vacuous if no machine
satisfied `Premises`. This module exhibits, for every four input words, a
concrete machine that satisfies the whole bundle, and applies the theorem to
it. The routine has one execution path (four iterations of its loop, for any
input), so one family of machines covers it.
-/

namespace Routines.Popcount128.Nonvacuity

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Witness

-- The bundle invokes the theorem.
theorem Premises.conclusion {base returnAddress input : BitVec 32} {memory : BitVec 32 → BitVec 32}
    {machine : Machine} (premises : Premises instructions base returnAddress input memory machine) :
    ∃ count, ReturnsIn instructions base returnAddress input memory machine count :=
  popcount128SailCorrect base returnAddress input memory machine premises

-- The four input words lie at `inputBase`, after the code at `codeBase`.
def inputBase : BitVec 32 := 0x3000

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
  [⟨.x10, inputBase⟩, ⟨.x2, 0⟩, ⟨.x3, 0⟩, ⟨.x4, 0⟩, ⟨.x5, 0⟩, ⟨.x6, 0⟩,
   ⟨.x7, 0⟩, ⟨.x8, 0⟩, ⟨.x9, 0⟩, ⟨.x11, 0⟩, ⟨.x12, 0⟩, ⟨.x13, 0⟩,
   ⟨.x14, 0⟩, ⟨.x15, 0⟩, ⟨.x16, 0⟩, ⟨.x17, 0⟩, ⟨.x18, 0⟩, ⟨.x19, 0⟩,
   ⟨.x20, 0⟩, ⟨.x21, 0⟩, ⟨.x22, 0⟩, ⟨.x23, 0⟩, ⟨.x24, 0⟩, ⟨.x25, 0⟩,
   ⟨.x26, 0⟩, ⟨.x27, 0⟩, ⟨.x28, 0⟩, ⟨.x29, 0⟩, ⟨.x30, 0⟩, ⟨.x31, 0⟩]

def witness (w0 w1 w2 w3 : BitVec 32) : Machine :=
  machine instructions (data w0 w1 w2 w3) arguments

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
  · exact ⟨_, argumentRead (arguments.take 1) (arguments.drop 2) ⟨.x2, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 2) (arguments.drop 3) ⟨.x3, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 3) (arguments.drop 4) ⟨.x4, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 4) (arguments.drop 5) ⟨.x5, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 5) (arguments.drop 6) ⟨.x6, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 6) (arguments.drop 7) ⟨.x7, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 7) (arguments.drop 8) ⟨.x8, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 8) (arguments.drop 9) ⟨.x9, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 0) (arguments.drop 1) ⟨.x10, inputBase⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 9) (arguments.drop 10) ⟨.x11, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 10) (arguments.drop 11) ⟨.x12, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 11) (arguments.drop 12) ⟨.x13, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 12) (arguments.drop 13) ⟨.x14, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 13) (arguments.drop 14) ⟨.x15, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 14) (arguments.drop 15) ⟨.x16, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 15) (arguments.drop 16) ⟨.x17, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 16) (arguments.drop 17) ⟨.x18, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 17) (arguments.drop 18) ⟨.x19, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 18) (arguments.drop 19) ⟨.x20, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 19) (arguments.drop 20) ⟨.x21, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 20) (arguments.drop 21) ⟨.x22, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 21) (arguments.drop 22) ⟨.x23, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 22) (arguments.drop 23) ⟨.x24, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 23) (arguments.drop 24) ⟨.x25, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 24) (arguments.drop 25) ⟨.x26, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 25) (arguments.drop 26) ⟨.x27, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 26) (arguments.drop 27) ⟨.x28, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 27) (arguments.drop 28) ⟨.x29, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 28) (arguments.drop 29) ⟨.x30, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 29) (arguments.drop 30) ⟨.x31, 0⟩
      (by simp [arguments]) _ _⟩

theorem satisfiable (w0 w1 w2 w3 : BitVec 32) :
    Premises instructions codeBase returnTo inputBase (memoryOf w0 w1 w2 w3) (witness w0 w1 w2 w3) where
  pc := pcRead _ _ argumentsValid
  nextPC := nextPCRead _ _ argumentsValid
  argument := argumentRead [] (arguments.drop 1) ⟨Register.x10, inputBase⟩ (by simp [arguments]) _ _
  words := by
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
  mode := mode _ _ argumentsValid
  multiply := ⟨misaValue,
    systemRead instructions (data w0 w1 w2 w3) argumentsValid (by decide)
      (by simp [system, Std.ExtDHashMap.get?_insert]),
    by decide⟩
  registers := registersStored w0 w1 w2 w3
  image := image _ _ argumentsValid (by decide)
  returnOutside := by unfold OutsideCode; decide

-- Split an arbitrary 128-bit value into the words at the four input addresses.
theorem coversEveryInput : Coverage instructions := by
  refine ⟨codeBase, returnTo, inputBase, fun bits => ?_⟩
  let word0 := bits.extractLsb' 0 32
  let word1 := bits.extractLsb' 32 32
  let word2 := bits.extractLsb' 64 32
  let word3 := bits.extractLsb' 96 32
  refine ⟨_, _, satisfiable word0 word1 word2 word3, ?_⟩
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

-- Apply correctness to the concrete machine for any four words.
theorem nonvacuous (w0 w1 w2 w3 : BitVec 32) :
    ∃ count, ReturnsIn instructions codeBase returnTo inputBase (memoryOf w0 w1 w2 w3)
      (witness w0 w1 w2 w3) count :=
  Premises.conclusion (satisfiable w0 w1 w2 w3)

end Routines.Popcount128.Nonvacuity
