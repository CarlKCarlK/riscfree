import Routines.Popcount128.Code
import Riscfree.RV32.Fetch

/-!
# Specification of `popcount128`

English specification: `popcount128(words)` returns the number of one bits
in the four 32-bit words that `words` points to, writes no memory, changes
only caller-saved registers, and returns to its caller.

This file is the statement a reviewer approves. The proof in
`Routines/Popcount128.lean` must prove `Spec` exactly as written here.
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
* `scratch`: each register the routine overwrites (`t0` and `a1`–`a7`)
  holds some value, as every register of a real hart does.
* `CodeImage`: the linked words lie at `base` in memory, word-aligned and
  fetchable.

The conclusion: after exactly 76 instructions (10 of setup, 16 for each
word, and 2 to return), the hart is at `returnAddress` with the number of
one bits of the 128-bit input in `a0`; memory is unchanged; and every
register other than `PC`, `nextPC`, `t0`, and `a0`–`a7` keeps its value.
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

-- The registers the routine overwrites besides `a0`: `t0` and `a1`–`a7`.
def scratchRegisters : List Register :=
  [.x5, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

-- A call of the routine at `base` with the four words at `input`.
structure Premises (base returnAddress input : BitVec 32) (memory : BitVec 32 → BitVec 32)
    (machine : Machine) : Prop where
  pc : machine.regs.get? Register.PC = some base
  nextPC : machine.regs.get? Register.nextPC = some base
  argument : machine.regs.get? Register.x10 = some input
  words : InputWords machine input memory
  mode : MachineMode machine returnAddress
  multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1
  scratch : ∀ register ∈ scratchRegisters, ∃ value, machine.regs.get? register = some value
  image : CodeImage instructions base machine

-- What the call guarantees.
def Conclusion (returnAddress input : BitVec 32) (memory : BitVec 32 → BitVec 32)
    (machine : Machine) : Prop :=
  ∃ final, run 76 machine = some final ∧
    final.regs.get? Register.PC = some returnAddress ∧
    final.regs.get? Register.x10 = some (BitVec.ofNat 32 (inputBits memory input).cpop.toNat) ∧
    final.mem = machine.mem ∧
    ∀ register ∉ Register.PC :: Register.nextPC :: Register.x10 :: scratchRegisters,
      final.regs.get? register = machine.regs.get? register

def Spec : Prop :=
  ∀ (base returnAddress input : BitVec 32) (memory : BitVec 32 → BitVec 32) (machine : Machine),
    Premises base returnAddress input memory machine → Conclusion returnAddress input memory machine

end Routines.Popcount128
