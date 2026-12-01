import Riscfree.Linked
import Routines.Popcount128
import Routines.Popcount128.Nonvacuity

/-!
# The registry of verified routines

Each entry connects a linked symbol of the `routines` crate to the table its
proof decodes, the reviewed statement, the theorem that proves it, and the
nonvacuity theorems. `just prove` reads this registry to check

* that every global function of the `routines` object is registered, so
  nothing appears verified by accident;
* each routine's linked bytes and control transfers in every executable;
* that each correctness and decoding theorem names the table, and that
  behavior and coverage match the digest a reviewer approved in
  `proof/Routines/approved-statements.txt`;
* a coverage proof and an application of correctness to concrete witnesses;
* the axioms on each routine's execution path.

Add one entry per routine, and import its proof and nonvacuity modules above.
`just reset-proof <symbol>` removes a routine's entry, imports, proof files,
and approval, so that `just prove` fails until it is proved again.
-/

namespace Routines

open Riscfree

def registry : List Routine :=
  [ { symbol := "popcount128"
      instructions := Popcount128.instructions
      correctness := ``Popcount128.popcount128SailCorrect
      statement := ``Popcount128.Spec
      nonvacuity := [``Popcount128.Nonvacuity.coversEveryInput,
        ``Popcount128.Nonvacuity.nonvacuous] } ]

end Routines
