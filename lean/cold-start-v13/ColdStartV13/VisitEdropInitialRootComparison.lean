import ColdStartV13.VisitEdropInitialPaidSignedQ
import ColdStartV13.VisitEdropInitialLengthQ
import ColdStartV13.VisitEdropRootClockClip
import ColdStartV13.VisitEdropFiniteSignedClock

namespace ColdStartV13.VisitEdropCombinedClockBill
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitGaussianSupply ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.OuterTableColumns
open ColdStartV13.VisitEdropInitialPaidSignedQ
open scoped ENNReal
noncomputable section
variable {d h : ℕ}

def rootError (C : Data d) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep step time : ℕ) : ℝ≥0∞ :=
  ∫⁻ o,∫⁻ w,ENNReal.ofReal
    |A (h:=h) C depth ξ history jstep step time (o,w)-Q (h:=h) C depth ξ history jstep step (o,w)|
    ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d

/-- The literal root part of the manuscript bill, independently of the local terms. -/
theorem root_payment : ∃ Amin : ℕ,∀{d h:ℕ} (C : Data d) (_hA : Amin≤C.A) (_hH : h+1=C.H)
    (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice) (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep step time : ℕ) (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (Ipos : ℝ≥0∞),
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    rootError (h:=h) C depth ξ history jstep step time ≤ error C (budget C step Λ ν Ipos) :=
  VisitEdropInitialPaidSignedQ.manuscript

/-- The actual clipped root endpoint compares to the retained signed compact read
on the original sampled-length law. No local term is used. -/
theorem root_averaged (C : Data d) (hH : h+1=C.H) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep step time : ℕ) (hE : rootError (h:=h) C h ξ history jstep step time≠⊤) :
    let Λ := phaseLaw C.frame h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
    (∫ o,∫ w,VisitEdropRootClockClip.clipped (h:=h) C ξ history jstep time step (o,w)
      ∂bracketMeasure C.L ∂baseMeasure d) ≤
      (∫ s,∫ w,VisitEdropInitialCompactSigned.value (h:=h) C.frame Λ (s,w)
        ∂bracketMeasure C.L ∂VisitLengthDensity.law d step) +
      (rootError (h:=h) C h ξ history jstep step time).toReal := by
  intro Λ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
  let π := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure π :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hEq : A (h:=h) C h ξ history jstep step time =
      VisitEdropRootClockClip.clipped (h:=h) C ξ history jstep time step := rfl
  have hAI : Integrable (A (h:=h) C h ξ history jstep step time) ((baseMeasure d).prod π) := by
    rw [hEq]
    exact (VisitEdropRootClockClip.actual C hH ξ history jstep time step).1
  have hR := (VisitEdropFiniteSignedClock.actual (baseMeasure d) π
    (A (h:=h) C h ξ history jstep step time) (Q (h:=h) C h ξ history jstep step) hAI
    (measurable_Q (h:=h) C h ξ history jstep step).aestronglyMeasurable
    (rootError (h:=h) C h ξ history jstep step time) hE le_rfl).2
  rw [hEq,VisitEdropInitialLengthQ.actual (h:=h) C h ξ history jstep step] at hR
  exact hR

end
end ColdStartV13.VisitEdropCombinedClockBill
#print axioms ColdStartV13.VisitEdropCombinedClockBill.root_payment
#print axioms ColdStartV13.VisitEdropCombinedClockBill.root_averaged
