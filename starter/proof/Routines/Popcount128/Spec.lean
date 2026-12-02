import Riscfree.RV32.CallContract

/-!
# Behavioral specification of `popcount128`

The caller supplies a reference to four initialized 32-bit words. Every
128-bit value is admissible. The pointer is nonnull, each word is aligned
and readable, and the one-past-end pointer is representable. The routine
returns the number of one bits and gets only a read grant for the input.
The reviewed upper limit on required stack storage is 64 bytes.

The shared machine contract governs the fixed image, ABI, stack, per-step
accesses and preservation. This specification is independent of the ELF.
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

-- Reviewed: the maximum stack a caller must supply.
def stackBudget : Nat := 64

structure Arguments where
  pointer : BitVec 32
  words : BitVec 32 → BitVec 32

def callerRegions (args : Arguments) : List CallerRegion :=
  (inputAddresses args.pointer).map fun address => ⟨⟨address.toNat, 4⟩, true, false⟩

def Spec : Behavior Arguments (BitVec 128) where
  stackBudget := stackBudget
  domain := fun _ => True
  regions := callerRegions
  bind := fun machine args bits =>
    machine.regs.get? Register.x10 = some args.pointer ∧
    InputWords machine args.pointer args.words ∧
    args.pointer ≠ 0 ∧ args.pointer.toNat + 16 < 2 ^ 32 ∧
    inputBits args.words args.pointer = bits
  post := fun _ bits _ final =>
    final.regs.get? Register.x10 = some (BitVec.ofNat 32 bits.cpop.toNat)

end Routines.Popcount128
