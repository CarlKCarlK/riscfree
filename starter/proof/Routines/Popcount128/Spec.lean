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

-- Reviewed: the maximum stack a caller must supply.
def stackBudget : Nat := 64

structure Arguments where
  pointer : BitVec 32
  words : BitVec 32 → BitVec 32

def callerRegions (args : Arguments) : List CallerRegion :=
  (inputAddresses args.pointer).map fun address => ⟨⟨address.toNat, 4⟩, true, false, false⟩

def Spec : Behavior Arguments (BitVec 128) where
  stackBudget := stackBudget
  domain := fun _ => True
  regions args _ := callerRegions args
  bind := fun machine args bits =>
    machine.regs.get? Register.x10 = some args.pointer ∧
    InputWords machine args.pointer args.words ∧
    args.pointer ≠ 0 ∧ args.pointer.toNat + 16 < 2 ^ 32 ∧
    inputBits args.words args.pointer = bits
  post := fun _ bits _ final =>
    final.regs.get? Register.x10 = some (BitVec.ofNat 32 bits.cpop.toNat)

end Routines.Popcount128
