import ColdStartV13.V0808MixedT4RawUpperFourth
import ColdStartV13.V0808MixedT4WeightedQ

/-! Actual original root-only scheduled high position score in L⁴.
Only qualitative finiteness is claimed; the sharp selected Q estimate
still uses the centered moment in its original way. -/
namespace ColdStartV13.V0808MixedT4RawUpperFourth
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllLabels (paths_inj)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
noncomputable section
variable {d : ℕ}

theorem actual (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) (g₁ g₂ : ℝ) :
    let D := canonical C depth hist step time g₁ g₂
    ∀ {t v : ℝ}, t∈Icc (0:ℝ) (1/2) → 10≤v →
      ∀ (E : D.Ambient≃D.Ambient), D.Chart t E → ∀ rv : D.Factor E v,
      Integrable (fun y=>‖D.highFaceMark t rv.fullDensity (face D.spare y)‖^4) (D.fullLaw E v) := by
  intro D t v ht hv E he rv
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hξ : 0<D.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hPaths : Function.Injective D.paths := paths_inj C.p (C.H-1)
  obtain ⟨_,h4⟩ := V0808DirectCenteredUpperFourth.actual (d:=d)
  have hF := h4 C depth hist step time g₁ g₂ D.reference ht hv D.reduction
    (fun j=>(D.reduction_bounds j).1) (fun j=>(D.reduction_bounds j).2) E he rv
  exact from_centered D hξ hPaths ht hv E he rv hF.1.1

end
end ColdStartV13.V0808MixedT4RawUpperFourth
#assert_standard_axioms ColdStartV13.V0808MixedT4RawUpperFourth.actual
