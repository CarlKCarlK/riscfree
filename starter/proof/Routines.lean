import Riscfree.Linked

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

The registry starts empty, so `just prove` fails until a routine is proved.
Add one entry per routine, and import its proof and nonvacuity modules above.
-/

namespace Routines

open Riscfree

def registry : List Routine := []

end Routines
