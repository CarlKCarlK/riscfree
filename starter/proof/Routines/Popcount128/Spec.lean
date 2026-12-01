import Riscfree.RV32.FirstReturn

/-!
# Specification of `popcount128`

English specification: `popcount128(words)` returns the number of one bits
in the four 32-bit words that `words` points to, writes no memory, changes
only caller-saved registers, and returns to its caller.

This file is the statement a reviewer approves. The proof in
`Routines/Popcount128.lean` must prove `Spec` applied to its linked instruction table.
`just prove` checks that the approved statement's digest in
`proof/Routines/approved-statements.txt` still matches, so a proof cannot
change or weaken it unnoticed.

The premises describe a call through the RISC-V C calling convention on the
pinned Sail model:

* `PC` holds `base`, the address of the routine's first instruction, and
  Sail's `nextPC` agrees with it, as it does at every instruction boundary.
* `a0` (`x10`) holds `input`, the address of the four words. A Rust
  `&[u32; 4]` is four-byte aligned.
* `InputWords`: each of the four words at `input`, `input + 4`, `input + 8`,
  and `input + 12` is word-aligned, in readable memory, and holds the word
  that `memory` gives for its address, little-endian.
* `MachineMode`: the hart is in machine mode with `MPRV` clear, landing pads
  and the host interface disabled, and `ra` holds a four-byte-aligned
  `returnAddress`.
* `multiply`: `misa` has the M extension, which the routine's `mul` needs.
* `registers`: every integer register slot is present, as on an RV32 hart.
* `CodeImage`: the linked words lie at `base` in memory, word-aligned and
  fetchable.
* `returnOutside`: the caller's return address is outside the routine image.

The routine reaches the caller after a positive, finite number of instructions.
Every retired instruction before then comes from the verified image and
preserves its code bytes. At return, `a0` holds the bit count and memory is
unchanged. Every modeled register outside the integer ABI's caller-saved
registers, `PC`, and `nextPC` keeps its value.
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

-- A call of the routine at `base` with the four words at `input`.
structure Premises (code : Code) (base returnAddress input : BitVec 32)
    (memory : BitVec 32 → BitVec 32) (machine : Machine) : Prop where
  pc : machine.regs.get? Register.PC = some base
  nextPC : machine.regs.get? Register.nextPC = some base
  argument : machine.regs.get? Register.x10 = some input
  words : InputWords machine input memory
  mode : MachineMode machine returnAddress
  multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1
  registers : IntegerRegistersPresent machine
  image : CodeImage code base machine
  returnOutside : OutsideCode code base returnAddress

-- The result and frame at the first return, with the count available for separate theorems.
def ReturnsIn (code : Code) (base returnAddress input : BitVec 32)
    (memory : BitVec 32 → BitVec 32) (machine : Machine) (count : Nat) : Prop :=
  ∃ final, FirstReturn code base returnAddress count machine final ∧
    final.regs.get? Register.x10 = some (BitVec.ofNat 32 (inputBits memory input).cpop.toNat) ∧
    final.mem = machine.mem ∧
    ∀ register ∉ CallClobbered, final.regs.get? register = machine.regs.get? register

def Spec (code : Code) : Prop :=
  ∀ (base returnAddress input : BitVec 32) (memory : BitVec 32 → BitVec 32) (machine : Machine),
    Premises code base returnAddress input memory machine →
    ∃ count, ReturnsIn code base returnAddress input memory machine count

-- Every bit pattern is realizable for the same fixed placement, for this image.
def Coverage (code : Code) : Prop :=
  ∃ base returnAddress input, ∀ bits : BitVec 128,
    ∃ memory machine, Premises code base returnAddress input memory machine ∧
      inputBits memory input = bits

end Routines.Popcount128
