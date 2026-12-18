import Riscfree.RV32.CallContract

/-!
# The machine's own return, and why certificates describe it

A `CallResult` is a statement about one execution: a `LinkedTrace` of Sail
steps from the entry state, under a stack range and an access policy, that
first reaches the return address after `count` steps. A correctness
certificate (`CorrectCall`) states that, for each admissible call, *some*
such result exists and satisfies the postcondition.

`FirstReturn` describes what the machine model itself does, with no image,
stack range or access policy: Sail's deterministic `step`, iterated by `run`
from the entry state, first reaches the return address after `count > 0`
steps. Every `CallResult` is a `FirstReturn` (`CallResult.firstReturn`), and
the first return from a state is unique (`FirstReturn.unique`). So a
certificate's result is the machine's actual return, and its postcondition
holds for the return the machine produces (`CorrectCall.observed`).

These are additions; no existing definition changes meaning.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

/-- Run with Sail's `step` from `entry`, the program counter first equals
`resume` after `count > 0` steps, in `final`. -/
def FirstReturn (resume : BitVec 32) (count : Nat) (entry final : Machine) : Prop :=
  0 < count ∧ run count entry = some final ∧ final.regs.get? Register.PC = some resume ∧
    ∀ earlier middle, 0 < earlier → earlier < count → run earlier entry = some middle →
      middle.regs.get? Register.PC ≠ some resume

/-- Every state a trace passes through before its last has a program counter
other than the trace's stop address. -/
theorem LinkedTrace.beforeStopAt {images : List LinkedImage} {range : StackRange}
    {policy : AccessPolicy} {stop : BitVec 32} {count : Nat} {start final : Machine}
    (trace : LinkedTrace images range policy stop count start final) :
    ∀ earlier middle, earlier < count → run earlier start = some middle →
      middle.regs.get? Register.PC ≠ some stop := by
  induction trace with
  | done =>
    intro earlier _ below
    exact absurd below (Nat.not_lt_zero _)
  | next image _ index pc beforeStop _ _ _ _ retired _ _ previous =>
    intro earlier middle below reached
    cases earlier with
    | zero =>
      simp only [run, Option.some.injEq] at reached
      subst reached
      rw [pc]
      intro same
      exact beforeStop (Option.some.inj same)
    | succ earlier =>
      simp only [run, retired, Option.bind_some] at reached
      exact previous earlier middle (by omega) reached

/-- Every verified call is the machine's own first return. -/
theorem CallResult.firstReturn {images : List LinkedImage} {range : StackRange}
    {policy : AccessPolicy} {resume : BitVec 32} {count : Nat} {entry final : Machine}
    (call : CallResult images range policy resume count entry final) :
    FirstReturn resume count entry final :=
  ⟨call.positive, call.trace.runs, call.returnPC,
    fun earlier middle _ below reached => call.trace.beforeStopAt earlier middle below reached⟩

/-- The first return from a state is unique: one count, one final state. -/
theorem FirstReturn.unique {resume : BitVec 32} {first second : Nat} {entry one other : Machine}
    (left : FirstReturn resume first entry one) (right : FirstReturn resume second entry other) :
    first = second ∧ one = other := by
  have earlier : ∀ {short long : Nat} {shorter longer : Machine},
      FirstReturn resume short entry shorter → FirstReturn resume long entry longer →
      ¬ short < long := by
    intro short long shorter longer returnsShort returnsLong below
    exact returnsLong.2.2.2 short shorter returnsShort.1 below returnsShort.2.1 returnsShort.2.2.1
  have counts : first = second := by
    rcases Nat.lt_trichotomy first second with below | same | above
    · exact absurd below (earlier left right)
    · exact same
    · exact absurd above (earlier right left)
  subst counts
  exact ⟨rfl, Option.some.inj (left.2.1.symm.trans right.2.1)⟩

/-- Two verified results of one call from one entry state, whatever their
images, stack ranges and policies, have the same count and final state. -/
theorem CallResult.unique {images other : List LinkedImage} {range otherRange : StackRange}
    {policy otherPolicy : AccessPolicy} {resume : BitVec 32} {first second : Nat}
    {entry one another : Machine}
    (left : CallResult images range policy resume first entry one)
    (right : CallResult other otherRange otherPolicy resume second entry another) :
    first = second ∧ one = another :=
  left.firstReturn.unique right.firstReturn

/-- A correctness certificate covers the machine's actual return: for an
admissible call, the return the machine produces is the certificate's
`CallResult`, and the postcondition holds for it. -/
theorem CorrectCall.observed {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image : ExecutableImage} {stackBytes : Nat}
    (correct : CorrectCall behavior image stackBytes)
    {args : Arguments} {input : Input} {resume sp : BitVec 32} {count : Nat}
    {entry final : Machine}
    (admissible : Admissible behavior image stackBytes args input resume sp entry)
    (observed : FirstReturn resume count entry final) :
    CallResult (image.program.images image.entry) (StackRange.below sp stackBytes)
      (callPolicy image (StackRange.below sp stackBytes) (behavior.regions args input))
      resume count entry final ∧
    behavior.post args input entry final := by
  obtain ⟨certifiedCount, certified, result, post⟩ := correct args input resume sp entry admissible
  obtain ⟨sameCount, sameFinal⟩ := result.firstReturn.unique observed
  subst sameCount
  subst sameFinal
  exact ⟨result, post⟩

end Riscfree.RV32
