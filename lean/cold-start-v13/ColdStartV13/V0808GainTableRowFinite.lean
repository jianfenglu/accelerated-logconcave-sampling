import ColdStartV13.V0808GainPathBracketFinite
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitCoefficientPrecisionCeiling

/-! The true selected table supremum is finite on the finite-KL
original phase, even when t, clock choice, and reductions range over
their full continuous domains. -/
namespace ColdStartV13.V0808GainTableRowFinite
open Set Filter Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitProjectionWeights ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open ColdStartV13.V0808GainPathBracketFinite (phase_bracket)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem row (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (j : C.Idx) (s : ℝ) :
    C.Z ht u Λ ζ j s≤ENNReal.ofReal (5*C.a*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν := by
  have hB : ∀ᵐ p ∂bracketMeasure C.L,max 10 p≤VisitCoefficientPrecisionCeiling.cap C := by
    filter_upwards [VisitCoefficientPrecisionCeiling.bracket C] with p hp
    linarith
  have hA (x : X) (i : Fin (C.w t u j).size) :
      Measurable (fun y=>C.obs t u j x y i) :=
    (render_continuous C.frame (reads C.p C.H d) C.p1 _).measurable.comp
      (measurable_const.prodMk measurable_id)
  exact phase_bracket Λ ν hKL (embedding C.p C.H ζ) (embedding_unit C.p1 _ ζ)
    (amplitude_bound (norm_sq_bounds C.p1 C.H ζ).2 s) C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode
    (C.w t u j).d (C.gain ht u j) (C.obs t u j) hA C.L C.pars.2.2 _ hB

end
end ColdStartV13.V0808GainTableRowFinite

#assert_standard_axioms ColdStartV13.V0808GainTableRowFinite.row
#print axioms ColdStartV13.V0808GainTableRowFinite.row
