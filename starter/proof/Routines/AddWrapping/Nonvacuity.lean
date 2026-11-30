import Routines.AddWrapping
import Riscfree.RV32.Witness

/-!
# The premises of `add_wrapping_u32`'s theorem can all hold

`AddWrapping.Spec` is conditional, so it would be vacuous if no machine
satisfied `Premises`. This module exhibits, for every pair of arguments, a
concrete machine that satisfies the whole bundle, and applies the theorem to
it. The routine has one execution path, so one family of machines covers it.
-/

namespace Routines.AddWrapping.Nonvacuity

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Witness

-- The bundle invokes the theorem.
theorem Premises.conclusion {base returnAddress left right : BitVec 32} {machine : Machine}
    (premises : Premises base returnAddress left right machine) :
    Conclusion returnAddress left right machine :=
  addWrappingU32SailCorrect base returnAddress left right machine premises

-- The routine's code at `codeBase` and the arguments in `a0` and `a1`.
def witness (left right : BitVec 32) : Machine :=
  machine instructions [] [⟨Register.x10, left⟩, ⟨Register.x11, right⟩]

theorem witnessValid (left right : BitVec 32) :
    Valid [⟨Register.x10, left⟩, ⟨Register.x11, right⟩] := by
  simp [Valid, systemKeys]

theorem satisfiable (left right : BitVec 32) :
    Premises codeBase returnTo left right (witness left right) where
  pc := pcRead _ _ (witnessValid left right)
  nextPC := nextPCRead _ _ (witnessValid left right)
  left := argumentRead [] [⟨Register.x11, right⟩] ⟨Register.x10, left⟩ (by simp) _ _
  right := argumentRead [⟨Register.x10, left⟩] [] ⟨Register.x11, right⟩ (by simp) _ _
  mode := mode _ _ (witnessValid left right)
  image := image _ _ (witnessValid left right) (by decide)

-- So the conclusion holds of concrete machines, including one that wraps.
theorem nonvacuous (left right : BitVec 32) : Conclusion returnTo left right (witness left right) :=
  Premises.conclusion (satisfiable left right)

example : Conclusion returnTo 0xffffffff 1 (witness 0xffffffff 1) := nonvacuous _ _

end Routines.AddWrapping.Nonvacuity
