import Routines.AddWrapping.Code
import Riscfree.RV32.Fetch

/-!
# Specification of `add_wrapping_u32`

English specification: `add_wrapping_u32(left, right)` returns
`left + right` modulo 2³², leaves memory unchanged, and returns to its caller.

This file is the statement a reviewer approves. The proof in
`Routines/AddWrapping.lean` must prove `Spec` exactly as written here.
`just prove` checks that the approved statement's hash in
`proof/Routines/approved-statements.txt` still matches, so a proof cannot
change or weaken it unnoticed.

The premises describe a call through the RISC-V C calling convention on the
pinned Sail model:

* `PC` holds `base`, the address of the routine's first instruction, and
  Sail's `nextPC` agrees with it, as it does at every instruction boundary.
* `a0` (`x10`) holds `left` and `a1` (`x11`) holds `right`.
* `MachineMode`: the hart is in machine mode with `MPRV` clear, landing pads
  and the host interface disabled, and `ra` holds a four-byte-aligned
  `returnAddress`.
* `CodeImage`: the linked words lie at `base` in memory, word-aligned and
  fetchable.

The conclusion: after exactly two instructions, the hart is at
`returnAddress` with the wrapped sum in `a0`; memory is unchanged; and every
register other than `PC`, `nextPC`, and `a0` keeps its value.
-/

namespace Routines.AddWrapping

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

-- A call of the routine at `base` with arguments `left` and `right`.
structure Premises (base returnAddress left right : BitVec 32) (machine : Machine) : Prop where
  pc : machine.regs.get? Register.PC = some base
  nextPC : machine.regs.get? Register.nextPC = some base
  left : machine.regs.get? Register.x10 = some left
  right : machine.regs.get? Register.x11 = some right
  mode : MachineMode machine returnAddress
  image : CodeImage instructions base machine

-- What the call guarantees.
def Conclusion (returnAddress left right : BitVec 32) (machine : Machine) : Prop :=
  ∃ final, run 2 machine = some final ∧
    final.regs.get? Register.PC = some returnAddress ∧
    final.regs.get? Register.x10 = some (BitVec.ofNat 32 (left.toNat + right.toNat)) ∧
    final.mem = machine.mem ∧
    ∀ register ∉ [Register.PC, .nextPC, .x10],
      final.regs.get? register = machine.regs.get? register

def Spec : Prop :=
  ∀ (base returnAddress left right : BitVec 32) (machine : Machine),
    Premises base returnAddress left right machine → Conclusion returnAddress left right machine

end Routines.AddWrapping
