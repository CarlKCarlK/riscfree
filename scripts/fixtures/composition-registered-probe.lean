import Routines.Popcount128.Spec

namespace Routines.Composition.RegisteredProbe

/-- Reaches the routine specification so the review must cover its shared
dependencies as well as this statement. -/
def CoversFourBytes : Prop :=
  4 ≤ Routines.Popcount128.Spec.stackBudget

end Routines.Composition.RegisteredProbe
