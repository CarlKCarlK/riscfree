import Riscfree.RV32.FirstReturn

/-!
# One call, whatever its argument types

A `Behavior` is typed by its arguments and its input, so statements about
calls to several routines would otherwise need one case for each routine. An
`Invocation` is one call of one specification: the specification, its
arguments and its abstract input. `Invocation.Admissible` and
`Invocation.Certified` are the shared contract's `Admissible` and
`CallResult` for it, with nothing added.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

structure Invocation where
  {Arguments : Type}
  {Input : Type}
  behavior : Behavior Arguments Input
  args : Arguments
  input : Input

/-- The call is admissible at `machine`. -/
def Invocation.Admissible (call : Invocation) (image : ExecutableImage) (stackBytes : Nat)
    (resume sp : BitVec 32) (machine : Machine) : Prop :=
  Riscfree.RV32.Admissible call.behavior image stackBytes call.args call.input resume sp machine

/-- One completed call as its specification and certificate describe it: an
admissible entry, a return after `count` steps within the call's grants, and
the postcondition. -/
structure Invocation.Certified (call : Invocation) (image : ExecutableImage) (stackBytes : Nat)
    (resume sp : BitVec 32) (count : Nat) (entry returned : Machine) : Prop where
  admissible : call.Admissible image stackBytes resume sp entry
  result : CallResult (image.program.images image.entry) (StackRange.below sp stackBytes)
    (callPolicy image (StackRange.below sp stackBytes) (call.behavior.regions call.args call.input))
    resume count entry returned
  post : call.behavior.post call.args call.input entry returned

/-- A certificate gives a certified call from every admissible entry. -/
theorem Invocation.returns {call : Invocation} {image : ExecutableImage} {stackBytes : Nat}
    {resume sp : BitVec 32} {entry : Machine} (correct : CorrectCall call.behavior image stackBytes)
    (admissible : call.Admissible image stackBytes resume sp entry) :
    ∃ count returned, call.Certified image stackBytes resume sp count entry returned :=
  have ⟨count, returned, result, post⟩ := correct _ _ _ _ _ admissible
  ⟨count, returned, admissible, result, post⟩

/-- A certificate covers the machine's actual return from an admissible
entry. -/
theorem Invocation.observed {call : Invocation} {image : ExecutableImage} {stackBytes count : Nat}
    {resume sp : BitVec 32} {entry returned : Machine}
    (correct : CorrectCall call.behavior image stackBytes)
    (admissible : call.Admissible image stackBytes resume sp entry)
    (observed : FirstReturn resume count entry returned) :
    call.Certified image stackBytes resume sp count entry returned :=
  have ⟨result, post⟩ := correct.observed admissible observed
  ⟨admissible, result, post⟩

end Riscfree.RV32
