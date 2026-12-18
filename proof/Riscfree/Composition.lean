import Lean

/-!
# Registered composition statements

A composition statement says what several verified routines guarantee together,
for example for every sequence of calls. `Routines.compositions` registers each
one with the theorem that proves it. The checker requires a person's approval
of the statement, as for a routine's specification, and requires the theorem to
prove exactly that statement.

The approval covers the statement and every definition it uses. It does not
cover the proof, so a proof may change freely. It names the linked images of
the registered routines without covering their instructions: the checker binds
each of those images to the executable separately.
-/

namespace Riscfree

structure CompositionStatement where
  /-- The name under which the statement is approved. No routine may share it. -/
  name : String
  /-- A definition of type `Prop`, without parameters. -/
  statement : Lean.Name
  /-- A theorem whose type is exactly `statement`. -/
  theoremName : Lean.Name

end Riscfree
