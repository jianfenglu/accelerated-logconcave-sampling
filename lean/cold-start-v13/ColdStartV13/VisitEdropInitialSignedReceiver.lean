import ColdStartV13.VisitEdropInitialCompactLogOuter
import ColdStartV13.VisitEdropFiniteSignedClock
import ColdStartV13.VisitEdropInitialLengthQ

namespace ColdStartV13.VisitEdropInitialSignedReceiver
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGaussianSupply ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitEdropInitialPaidSignedQ
open ColdStartV13.VisitEdropInitialCompactSigned ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The compact signed term is now a real integrable actual sampled Q,
and upper-bounds the literal original initial clock after paying
exactly its certified absolute remainder. -/
theorem actual : ∃ Amin:ℕ,∀{d h:ℕ} (C : Data d) (_hA : Amin≤C.A) (_hH : h+1=C.H)
    (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice)
    (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep step time : ℕ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞) (_hI : Ipos≠⊤),
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    let B := budget C step Λ ν Ipos
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    Integrable (Q (h:=h) C depth ξ history jstep step)
      ((baseMeasure d).prod (bracketMeasure (C.L:ℝ))) ∧
    (∫ o,∫ w,A (h:=h) C depth ξ history jstep step time (o,w) ∂bracketMeasure C.L ∂baseMeasure d)≤
      (∫ s,∫ w,value (h:=h) C.frame Λ (s,w) ∂bracketMeasure C.L ∂VisitLengthDensity.law d step)+
        (error C B).toReal := by
  obtain ⟨Amin,H⟩ := VisitEdropInitialPaidSignedQ.manuscript
  refine ⟨Amin,?_⟩
  intro d h C hA hH i a u depth ξ hξ history jstep step time ν _ Ipos hI Λ B hKL
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  let π := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure π :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hAint := VisitEdropInitialCompactLogMean.actual_outer (h:=h) C depth hξ history jstep step time
  have hQ : AEStronglyMeasurable (Q (h:=h) C depth ξ history jstep step) ((baseMeasure d).prod π) :=
    (measurable_Q (h:=h) C depth ξ history jstep step).aestronglyMeasurable
  have hF : error C B≠⊤ := error_finite C step Λ ν Ipos hI hKL
  have hPay := H C hA hH i a u depth hξ history jstep step time ν Ipos hKL
  obtain ⟨hI',hB⟩ := VisitEdropFiniteSignedClock.actual (baseMeasure d) π
    (A (h:=h) C depth ξ history jstep step time) (Q (h:=h) C depth ξ history jstep step)
    hAint hQ (error C B) hF hPay
  have hLength := VisitEdropInitialLengthQ.actual (h:=h) C depth ξ history jstep step
  simpa only [π,hLength] using And.intro hI' hB

end
end ColdStartV13.VisitEdropInitialSignedReceiver
#print axioms ColdStartV13.VisitEdropInitialSignedReceiver.actual
