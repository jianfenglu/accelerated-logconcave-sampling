import ColdStartV13.VisitEdropInitialRootComparison
import ColdStartV13.VisitEdropClockBudgetFinite
import ColdStartV13.VisitEdropClockPriceFinite
import ColdStartV13.VisitImpulseClockCharges
import ColdStartV13.VisitImpulseLocalEntropyInputSelected
import ColdStartV13.VisitImpulseNativeHhatAllClocks
import ColdStartV13.StandardAxiomAudit

/-! The actual root payment and the original two local numerical charges
use the same phase law, sampled length, physical reduction and budget.
The root witness was already identified on this original law, so the
combined price need not reconstruct it. -/
namespace ColdStartV13.VisitEdropCombinedClockBill
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitGaussianSupply ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.OuterTableColumns
open ColdStartV13.VisitEdropInitialPaidSignedQ ColdStartV13.VisitImpulseClockEstimates
open scoped ENNReal
noncomputable section

theorem actual : ∃ Amin : ℕ,∀{d h:ℕ} (C : Data d) (_hA : Amin≤C.A) (_hH : h+1=C.H)
    (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice) (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep step time : ℕ) (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (Ipos : ℝ≥0∞),
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    rootError (h:=h) C depth ξ history jstep step time+localSigned C step Λ+localLag C step Λ ≤
      clockPrice C*ENNReal.ofReal (Real.sqrt C.a)*budget C step Λ ν Ipos := by
  obtain ⟨A₀,H₀⟩ := root_payment
  obtain ⟨A₁,H₁⟩ := VisitImpulseLocalEntropyInputSelected.manuscript
  obtain ⟨A₂,H₂⟩ := VisitImpulseNativeHhatAllClocks.actual
  refine ⟨max A₀ (max A₁ A₂),?_⟩
  intro d h C hA hH i a u depth ξ hξ history jstep step time ν _ Ipos Λ hKL
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  let B := budget C step Λ ν Ipos
  have hA₀ : A₀≤C.A := (le_max_left _ _).trans hA
  have hA₁ : A₁≤C.A := (le_max_left _ _).trans ((le_max_right _ _).trans hA)
  have hA₂ : A₂≤C.A := (le_max_right _ _).trans ((le_max_right _ _).trans hA)
  have ht : (0:ℝ)∈Icc 0 (1/2) := by norm_num
  have hr : rootError (h:=h) C depth ξ history jstep step time ≤ error C B :=
    H₀ (h:=h) C hA₀ hH i a u depth hξ history jstep step time ν Ipos hKL
  have hScore := H₁ C hA₁ Λ ν hKL step Ipos ht (physical C)
  have hLag := H₂ C hA₂ step Λ ν hKL Ipos ht (physical C)
  have hBudget : VisitImpulseLocalClockActualSelected.manuscriptT C step Λ ν Ipos = B := rfl
  rw [hBudget] at hScore hLag
  have hs : localSigned C step Λ≤localScorePrice C*ENNReal.ofReal C.a*B := hScore
  have hl : localLag C step Λ≤localLagPrice C*ENNReal.ofReal C.a*B := hLag
  exact VisitEdropClockBillFinite.sum_original C B _ _ _ _ _ hr hs hl

end
end ColdStartV13.VisitEdropCombinedClockBill

#assert_standard_axioms ColdStartV13.VisitEdropCombinedClockBill.actual
#print axioms ColdStartV13.VisitEdropCombinedClockBill.actual
