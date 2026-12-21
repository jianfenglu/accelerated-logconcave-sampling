import ColdStartV13.VisitEdropInitialQRepresentative
import ColdStartV13.VisitEdropInitialLengthTransport

namespace ColdStartV13.VisitEdropInitialLengthQ
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitGaussianSupply ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open ColdStartV13.VisitEdropInitialPaidSignedQ ColdStartV13.VisitEdropInitialCompactSigned
open ColdStartV13.VisitInitialEntropyInitialSignedAverage
noncomputable section
variable {d h : ℕ}

/-- The actual signed native root term has exactly the original length
law average and the original precision bracket. This is an equality
of the retained sign, irrespective of the choice of Gaussian
representative for the length outside its physical support. -/
theorem actual (C : Data d) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep step : ℕ) :
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    (∫ o,∫ w,Q (h:=h) C depth ξ history jstep step (o,w) ∂bracketMeasure C.L ∂baseMeasure d)=
      ∫ s,∫ w,value (h:=h) C.frame Λ (s,w) ∂bracketMeasure C.L ∂VisitLengthDensity.law d step := by
  intro Λ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  obtain ⟨hF,hK⟩ := VisitEdropInitialActualGeometry.actual C
  exact transport C step (value (h:=h) C.frame Λ)
    (value_measurable (h:=h) C.frame Λ hF hK)

end
end ColdStartV13.VisitEdropInitialLengthQ
#print axioms ColdStartV13.VisitEdropInitialLengthQ.clip_ae
#print axioms ColdStartV13.VisitEdropInitialLengthQ.actual
