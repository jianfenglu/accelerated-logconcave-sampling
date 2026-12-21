import ColdStartV13.VisitImpulseLocalSignedObservables
import ColdStartV13.VisitImpulseNativeHhatAllClocks
import ColdStartV13.VisitInitialEntropyActualAverage

namespace ColdStartV13.VisitImpulseClockEstimates
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def physical {d : ℕ} (C : Data d) : Reduction C.p C.H := fun _=>⟨1,by norm_num⟩

def localSigned (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : ℝ≥0∞ :=
  VisitInitialEntropyActualAverage.actualAvg C step Λ
    (fun s x p=>ENNReal.ofReal |VisitImpulseLocalEntropyInputSelected.tested C Λ (physical C) s x p|)

def localLag (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0:ℝ) 1,∑ j : VisitImpulseLocalClockSelectedSum.Selected C,
    ∫⁻ s,∫⁻ x,∫⁻ p,VisitImpulseNativeMixedBill.cross C
      (VisitImpulseNativeHhatAllClocks.choice C t) Λ x j.1 j.2 (physical C) s (max 10 p)
      ∂bracketMeasure C.L ∂Λ.fst ∂VisitLengthDensity.law d step

end
end ColdStartV13.VisitImpulseClockEstimates
#print axioms ColdStartV13.VisitImpulseClockEstimates.localSigned
#print axioms ColdStartV13.VisitImpulseClockEstimates.localLag
