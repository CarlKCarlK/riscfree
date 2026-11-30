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
    {machine : Machine} (premises : Premises base returnAddress input memory machine) :
    Conclusion returnAddress input memory machine :=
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

-- `a0` points to the words, and every scratch register holds zero.
def arguments : List Assignment :=
  [⟨Register.x10, inputBase⟩, ⟨Register.x5, 0⟩, ⟨Register.x11, 0⟩, ⟨Register.x12, 0⟩,
   ⟨Register.x13, 0⟩, ⟨Register.x14, 0⟩, ⟨Register.x15, 0⟩, ⟨Register.x16, 0⟩, ⟨Register.x17, 0⟩]

def witness (w0 w1 w2 w3 : BitVec 32) : Machine :=
  machine instructions (data w0 w1 w2 w3) arguments

theorem argumentsValid : Valid arguments := by
  simp [Valid, arguments, systemKeys]

theorem scratchStored (w0 w1 w2 w3 : BitVec 32) :
    ∀ register ∈ scratchRegisters, ∃ value, (witness w0 w1 w2 w3).regs.get? register = some value := by
  intro register member
  simp only [scratchRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, argumentRead [⟨Register.x10, inputBase⟩] (arguments.drop 2) ⟨Register.x5, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 2) (arguments.drop 3) ⟨Register.x11, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 3) (arguments.drop 4) ⟨Register.x12, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 4) (arguments.drop 5) ⟨Register.x13, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 5) (arguments.drop 6) ⟨Register.x14, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 6) (arguments.drop 7) ⟨Register.x15, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 7) (arguments.drop 8) ⟨Register.x16, 0⟩
      (by simp [arguments]) _ _⟩
  · exact ⟨_, argumentRead (arguments.take 8) [] ⟨Register.x17, 0⟩ (by simp) _ _⟩

theorem satisfiable (w0 w1 w2 w3 : BitVec 32) :
    Premises codeBase returnTo inputBase (memoryOf w0 w1 w2 w3) (witness w0 w1 w2 w3) where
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
  scratch := scratchStored w0 w1 w2 w3
  image := image _ _ argumentsValid (by decide)

-- So the conclusion holds of concrete machines, for every four input words.
theorem nonvacuous (w0 w1 w2 w3 : BitVec 32) :
    Conclusion returnTo inputBase (memoryOf w0 w1 w2 w3) (witness w0 w1 w2 w3) :=
  Premises.conclusion (satisfiable w0 w1 w2 w3)

-- For example, all 128 bits set, which `popcount128` returns as 128.
example : Conclusion returnTo inputBase (memoryOf 0xffffffff 0xffffffff 0xffffffff 0xffffffff)
    (witness 0xffffffff 0xffffffff 0xffffffff 0xffffffff) := nonvacuous _ _ _ _

end Routines.Popcount128.Nonvacuity
