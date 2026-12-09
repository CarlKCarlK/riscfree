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
theorem init_establishes_inc
    {args : CellInit.Arguments} {value : BitVec 32} {m0 m1 next : Machine}
    (initBind : CellInit.Spec.bind m0 args value)
    (initPost : CellInit.Spec.post args value m0 m1)
    (noOverflow : value.toNat < 2 ^ 32 - 1)
    (callerMem : next.mem = m1.mem)
    (callerA0 : next.regs.get? Register.x10 = some args.ptr) :
    CellInc.Spec.domain value ∧ CellInc.Spec.bind next ⟨args.ptr⟩ value := by
  refine ⟨noOverflow, callerA0, initBind.2.2, ?_⟩
  rcases initPost with ⟨b0, b1, b2, b3, h0, h1, h2, h3, hval⟩
  exact ⟨b0, b1, b2, b3, by simpa [callerMem] using h0, by simpa [callerMem] using h1,
    by simpa [callerMem] using h2, by simpa [callerMem] using h3, hval⟩

/-- `CellInc`'s postcondition re-establishes `CellInc`'s `domain` and `bind`
preconditions for a subsequent call when the incremented value still fits. -/
theorem inc_establishes_inc
    {args : CellInc.Arguments} {value : BitVec 32} {m0 m1 next : Machine}
    (incBind : CellInc.Spec.bind m0 args value)
    (incPost : CellInc.Spec.post args value m0 m1)
    (nextFits : (value + 1#32).toNat < 2 ^ 32 - 1)
    (callerMem : next.mem = m1.mem)
    (callerA0 : next.regs.get? Register.x10 = some args.ptr) :
    CellInc.Spec.domain (value + 1#32) ∧ CellInc.Spec.bind next args (value + 1#32) := by
  refine ⟨nextFits, callerA0, incBind.2.1, ?_⟩
  rcases incPost.1 with ⟨b0, b1, b2, b3, h0, h1, h2, h3, hval⟩
  exact ⟨b0, b1, b2, b3, by simpa [callerMem] using h0, by simpa [callerMem] using h1,
    by simpa [callerMem] using h2, by simpa [callerMem] using h3, hval⟩

end Routines.Composition.Cell
