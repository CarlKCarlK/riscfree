import Riscfree.RV32.StackBudget

/-!
# Specification of `popcount128`

`popcount128(words)` counts the one bits in four 32-bit words and returns
to its caller. The implementation needs at most `stackBudget` bytes of stack
below the entry stack pointer, a number a reviewer approves, and the statement
covers every caller that supplies at least that much. Every store lies inside the stack the implementation needs, even a store that
would leave the byte values unchanged or that a later store undoes. Every data
load reads only that stack or the four input words, which lie outside it;
instructions are fetched only from the linked code. Throughout execution the
stack pointer stays between its entry value minus the implementation's stack
requirement and its entry value, inclusive. At return, the stack
pointer and every modeled register outside the integer ABI's caller-saved
registers, PC and nextPC have their entry values, as does memory outside the
stack.

The caller supplies the linked code, an aligned and writable stack, four
aligned readable input words, and a machine in the shared RV32 call-entry
state with the M extension enabled. Every retired instruction comes from the
linked image, and a first return occurs after finitely many instructions.
For the same stack size, every 128-bit input must be realizable at one fixed
placement. The proof certifies this behavior and coverage together.
-/

namespace Routines.Popcount128

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

-- The addresses of the four input words.
def inputAddresses (input : BitVec 32) : List (BitVec 32) :=
  [input, input + 4, input + 8, input + 12]

-- The four input words as one 128-bit value, the first word least significant.
def inputBits (memory : BitVec 32 → BitVec 32) (input : BitVec 32) : BitVec 128 :=
  memory (input + 12) ++ memory (input + 8) ++ memory (input + 4) ++ memory input

-- Each input word is aligned, readable, and holds `memory address`, little-endian.
def InputWords (machine : Machine) (input : BitVec 32) (memory : BitVec 32 → BitVec 32) : Prop :=
  ∀ address ∈ inputAddresses input,
    ∃ regions region byte0 byte1 byte2 byte3,
      Sail.readReg Register.pma_regions machine = .ok regions machine ∧
      matching_pma regions (.Physaddr (address.setWidth 34)) 4 = some region ∧
      region.attributes.readable = true ∧ address.toNat % 4 = 0 ∧
      machine.mem[address.toNat]? = some byte0 ∧ machine.mem[address.toNat + 1]? = some byte1 ∧
      machine.mem[address.toNat + 2]? = some byte2 ∧ machine.mem[address.toNat + 3]? = some byte3 ∧
      memory address = byte3 ++ byte2 ++ byte1 ++ byte0

-- The bytes of the four input words: the only data, besides its stack, that
-- the routine may read.
def InputBytes (input : BitVec 32) : Readable :=
  fun byte => ∃ address ∈ inputAddresses input, address.toNat ≤ byte ∧ byte < address.toNat + 4

-- A call of the routine at `base` with four words outside the private stack.
structure Premises (code : Code) (base returnAddress input stackPointer : BitVec 32)
    (stackBytes : Nat) (memory : BitVec 32 → BitVec 32) (machine : Machine) : Prop where
  entry : CallEntry code base returnAddress stackPointer stackBytes machine
  argument : machine.regs.get? Register.x10 = some input
  words : InputWords machine input memory
  inputOutsideStack : ∀ address ∈ inputAddresses input, ∀ offset < 4,
    ¬ StackContains stackPointer stackBytes (address.toNat + offset) 1
  multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1

-- The result and frame at the first return, with the count available for separate theorems.
def ReturnsIn (code : Code) (base returnAddress input stackPointer : BitVec 32) (stackBytes : Nat)
    (memory : BitVec 32 → BitVec 32) (machine : Machine) (count : Nat) : Prop :=
  ∃ final, FirstReturn code base returnAddress stackPointer stackBytes (InputBytes input) count
      machine final ∧
    final.regs.get? Register.x10 = some (BitVec.ofNat 32 (inputBits memory input).cpop.toNat) ∧
    StackFrame stackPointer stackBytes machine final ∧
    ∀ register ∉ CallClobbered, final.regs.get? register = machine.regs.get? register

def Correct (code : Code) (stackBytes : Nat) : Prop :=
  ∀ (base returnAddress input stackPointer : BitVec 32)
    (memory : BitVec 32 → BitVec 32) (machine : Machine),
    Premises code base returnAddress input stackPointer stackBytes memory machine →
    ∃ count, ReturnsIn code base returnAddress input stackPointer stackBytes memory machine count

-- Every bit pattern is realizable for the same fixed placement, for this image.
def Coverage (code : Code) (stackBytes : Nat) : Prop :=
  ∃ base returnAddress input stackPointer, ∀ bits : BitVec 128,
    ∃ memory machine, Premises code base returnAddress input stackPointer stackBytes memory machine ∧
      inputBits memory input = bits

-- Reviewed: the most stack, in bytes below the entry stack pointer, that any
-- caller must supply. Implementations may need less; none may need more.
def stackBudget : Nat := 64

def Spec (code : Code) : Prop :=
  WithinStackBudget stackBudget (Correct code) (Coverage code)

end Routines.Popcount128
