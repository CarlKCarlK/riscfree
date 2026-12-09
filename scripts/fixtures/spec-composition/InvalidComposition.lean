import Riscfree.RV32.CallContract
import Riscfree.Spec.Cell
import Routines.CellInit.Spec
import Routines.CellInc.Spec

/-!
# Negative regression fixture: invalid composition claim

Omits the `value.toNat < 2 ^ 32 - 1` overflow guard required by `CellInc.Spec.domain`.
`just check-specs` must reject this module.
-/

namespace Routines.Composition.InvalidCell

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.Spec.Cell

theorem invalid_init_establishes_inc
    {args : CellInit.Arguments} {value : BitVec 32} {m0 m1 next : Machine}
    (initBind : CellInit.Spec.bind m0 args value)
    (initPost : CellInit.Spec.post args value m0 m1)
    (callerMem : next.mem = m1.mem)
    (callerA0 : next.regs.get? Register.x10 = some args.ptr) :
    CellInc.Spec.domain value ∧ CellInc.Spec.bind next ⟨args.ptr⟩ value := by
  refine ⟨?_, callerA0, initBind.2.2, ?_⟩
  · omega
  · rcases initPost with ⟨b0, b1, b2, b3, h0, h1, h2, h3, hval⟩
    exact ⟨b0, b1, b2, b3, by simpa [callerMem] using h0, by simpa [callerMem] using h1,
      by simpa [callerMem] using h2, by simpa [callerMem] using h3, hval⟩

end Routines.Composition.InvalidCell
