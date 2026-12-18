import Routines.Composition.Cell

namespace Routines.CellCompositionProof

open Routines.Composition.Cell

theorem init_establishes_inc : InitEstablishesInc := by
  intro args value m0 m1 next initBind initPost noOverflow callerMem callerA0
  refine ⟨noOverflow, callerA0, initBind.2.2, ?_⟩
  rcases initPost with ⟨b0, b1, b2, b3, h0, h1, h2, h3, hval⟩
  exact ⟨b0, b1, b2, b3, by simpa [callerMem] using h0, by simpa [callerMem] using h1,
    by simpa [callerMem] using h2, by simpa [callerMem] using h3, hval⟩

theorem inc_establishes_inc : IncEstablishesInc := by
  intro args value m0 m1 next incBind incPost nextFits callerMem callerA0
  refine ⟨nextFits, callerA0, incBind.2.1, ?_⟩
  rcases incPost.1 with ⟨b0, b1, b2, b3, h0, h1, h2, h3, hval⟩
  exact ⟨b0, b1, b2, b3, by simpa [callerMem] using h0, by simpa [callerMem] using h1,
    by simpa [callerMem] using h2, by simpa [callerMem] using h3, hval⟩

end Routines.CellCompositionProof
