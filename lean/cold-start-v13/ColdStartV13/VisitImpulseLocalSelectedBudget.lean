import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.ClockScheduledTableAddresses

open MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open scoped ENNReal
noncomputable section
variable {d : ℕ}

namespace ColdStartV13.VisitImpulseLocalClockActualSelected
def manuscriptT (C:Data d) (step:ℕ) (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
    (ν:Measure (V (Fin d))) (Ipos:ℝ≥0∞):ℝ≥0∞ :=
  C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*ClockScheduledHstarPrice.Data.excess Λ ν+
    ENNReal.ofReal (Precision.ε₀ C.A C.k)^2

end ColdStartV13.VisitImpulseLocalClockActualSelected

namespace ColdStartV13.VisitImpulseLocalClockSelectedSum
abbrev Selected (C:Data d):=Root C.p × Prefix C.p C.H

end ColdStartV13.VisitImpulseLocalClockSelectedSum
end
#print axioms ColdStartV13.VisitImpulseLocalClockActualSelected.manuscriptT
#print axioms ColdStartV13.VisitImpulseLocalClockSelectedSum.Selected
