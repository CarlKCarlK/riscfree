import Riscfree.RV32.CallContract
import Riscfree.Spec.Cell
import Routines.CellInit.Spec
import Routines.CellInc.Spec

/-!
# Formal specification composition for the generic cell fixture

Establishes that `CellInit.Spec`'s postcondition supplies the initialized-cell
preconditions of `CellInc.Spec`, and that `CellInc.Spec` preserves them for
repeated calls, subject to explicit caller obligations between calls.
-/

namespace Routines.Composition.Cell

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.Spec.Cell

/-- `CellInit`'s postcondition establishes `CellInc`'s `domain` and `bind`
preconditions, given explicit caller obligations for setting up the next call's
`a0` register and preserving memory between calls. -/
def InitEstablishesInc : Prop :=
  ∀ {args : CellInit.Arguments} {value : BitVec 32} {m0 m1 next : Machine},
    (CellInit.Spec.bind m0 args value) →
    (CellInit.Spec.post args value m0 m1) →
    (value.toNat < 2 ^ 32 - 1) →
    (next.mem = m1.mem) →
    (next.regs.get? Register.x10 = some args.ptr) →
    CellInc.Spec.domain value ∧ CellInc.Spec.bind next ⟨args.ptr⟩ value

/-- `CellInc`'s postcondition re-establishes `CellInc`'s `domain` and `bind`
preconditions for a subsequent call when the incremented value still fits. -/
def IncEstablishesInc : Prop :=
  ∀ {args : CellInc.Arguments} {value : BitVec 32} {m0 m1 next : Machine},
    (CellInc.Spec.bind m0 args value) →
    (CellInc.Spec.post args value m0 m1) →
    ((value + 1#32).toNat < 2 ^ 32 - 1) →
    (next.mem = m1.mem) →
    (next.regs.get? Register.x10 = some args.ptr) →
    CellInc.Spec.domain (value + 1#32) ∧ CellInc.Spec.bind next args (value + 1#32)

end Routines.Composition.Cell
