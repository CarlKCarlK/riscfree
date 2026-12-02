import Riscfree.RV32.StackBudget

/-!
# Specification of `popcount128`

`popcount128(words)` counts the one bits in four 32-bit words and returns to
its caller. The statement is about machine code under the RV32 integer
calling convention, for an implementation in any source language: a
`Program` of the routine's code and any helper images at fixed offsets from
it, loaded at any legal address.

The implementation needs at most `stackBudget` bytes of stack below the entry
stack pointer, a number a reviewer approves, and the statement covers every
caller that supplies at least that much. Throughout execution the stack
pointer stays between its entry value minus the implementation's stack
requirement and its entry value, inclusive. The routine's access policy
(`Policy`) allows stores only within that stack, and loads only from that
stack and the four input words, each of 1, 2, or 4 bytes. Every store is
checked, even one that leaves the bytes unchanged or that a later store
undoes. Instructions are fetched only from the program's images. At return,
the stack pointer and every modeled register outside the convention's
caller-saved registers, PC and nextPC have their entry values, as does memory
outside the stack.

The caller supplies the loaded program, accessible stack, four aligned
readable input words at a nonzero address whose one-past-the-end address,
`input + 16`, is representable, and a machine in the RV32 call-entry state
with the M extension enabled. The four input words lie outside the stack.
The nonzero address and representable end are requirements of this routine.
A valid Rust reference to four words satisfies those address requirements. A first return occurs after finitely
many instructions. For the same stack size, every 128-bit input must be
realizable at one fixed placement. The proof certifies this behavior and
coverage together.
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

-- The bytes of the four input words.
def InputBytes (input : BitVec 32) (byte : Nat) : Prop :=
  ∃ address ∈ inputAddresses input, address.toNat ≤ byte ∧ byte < address.toNat + 4

-- The data accesses the routine may make: loads of 1, 2, or 4 bytes, every
-- byte on its stack or in the input words, and stores of 1, 2, or 4 bytes on
-- its stack.
def Policy (stack : StackRange) (input : BitVec 32) : AccessPolicy :=
  ⟨fun address width => width ∈ [1, 2, 4] ∧ ∀ byte, address ≤ byte → byte < address + width →
      stack.contains byte 1 ∨ InputBytes input byte,
    fun address width => width ∈ [1, 2, 4] ∧ stack.contains address width⟩

-- A call of the program at `base` with four words outside the stack.
structure Premises (program : Program) (base returnAddress input stackPointer : BitVec 32)
    (stackBytes : Nat) (memory : BitVec 32 → BitVec 32) (machine : Machine) : Prop where
  entry : CallEntry program base returnAddress stackPointer stackBytes machine
  argument : machine.regs.get? Register.x10 = some input
  words : InputWords machine input memory
  -- The input is at a nonzero address, and its one-past-the-end address is representable.
  nonnull : input ≠ 0
  endRepresentable : input.toNat + 16 < 2 ^ 32
  inputOutsideStack : ∀ address ∈ inputAddresses input, ∀ offset < 4,
    ¬ (StackRange.below stackPointer stackBytes).contains (address.toNat + offset) 1
  multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1

-- The result and frame at the first return, with the count available for separate theorems.
def ReturnsIn (program : Program) (base returnAddress input stackPointer : BitVec 32)
    (stackBytes : Nat) (memory : BitVec 32 → BitVec 32) (machine : Machine) (count : Nat) : Prop :=
  ∃ final,
    CallResult (program.images base) (StackRange.below stackPointer stackBytes)
      (Policy (StackRange.below stackPointer stackBytes) input) returnAddress count machine final ∧
    final.regs.get? Register.x10 = some (BitVec.ofNat 32 (inputBits memory input).cpop.toNat) ∧
    ∀ byte, ¬ (StackRange.below stackPointer stackBytes).contains byte 1 →
      final.mem[byte]? = machine.mem[byte]?

def Correct (program : Program) (stackBytes : Nat) : Prop :=
  ∀ (base returnAddress input stackPointer : BitVec 32)
    (memory : BitVec 32 → BitVec 32) (machine : Machine),
    Premises program base returnAddress input stackPointer stackBytes memory machine →
    ∃ count, ReturnsIn program base returnAddress input stackPointer stackBytes memory machine count

-- Every bit pattern is realizable for the same fixed placement, for this program.
def Coverage (program : Program) (stackBytes : Nat) : Prop :=
  ∃ base returnAddress input stackPointer, ∀ bits : BitVec 128,
    ∃ memory machine, Premises program base returnAddress input stackPointer stackBytes memory machine ∧
      inputBits memory input = bits

-- Reviewed: the most stack, in bytes below the entry stack pointer, that any
-- caller must supply. Implementations may need less; none may need more.
def stackBudget : Nat := 64

def Spec (program : Program) : Prop :=
  WithinStackBudget stackBudget (Correct program) (Coverage program)

end Routines.Popcount128
