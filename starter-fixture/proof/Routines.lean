import Riscfree.Linked
import Routines.AddWrapping
import Routines.AddWrapping.Nonvacuity

/-!
# The registry of verified routines

Each entry connects a linked symbol of the `routines` crate to the table its
proof decodes, the reviewed statement, the theorem that proves it, and the
nonvacuity theorems. `just prove` reads this registry to check

* that every global function of the `routines` object is registered, so
  nothing appears verified by accident;
* each routine's linked bytes and control transfers in every executable;
* that each correctness theorem proves exactly its statement, and that the
  statement still matches the digest a reviewer approved in
  `proof/Routines/approved-statements.txt`;
* that each nonvacuity theorem uses the correctness theorem;
* the axioms on each routine's execution path.

Add one entry per new routine.
-/

namespace Routines

open Riscfree

def registry : List Routine :=
  [ { symbol := "add_wrapping_u32"
      instructions := AddWrapping.instructions
      correctness := ``AddWrapping.addWrappingU32SailCorrect
      statement := ``AddWrapping.Spec
      nonvacuity := [``AddWrapping.Nonvacuity.nonvacuous] } ]

end Routines
