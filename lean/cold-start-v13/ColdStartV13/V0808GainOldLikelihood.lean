import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualMovingGainLikelihood

/-! The actual fixed-length only likelihood selector, with the
same refreshed original phase and standardized β observation.
This isolates the already rebuilt theorem without the full-deck
graph. Choice is per precision, once and before length or chart. -/
namespace ColdStartV13.V0808GainOldLikelihood
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.ComparisonTableTree (Frame)
open scoped ContDiff
noncomputable section

theorem actual {d rows : ℕ} {q L : ℝ} (F : Frame rows q L (Space d))
    (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ) :
    let Λ := phaseLaw F depth ξ history (step+1)
    ∃ k : ℝ→Joint (Space d)→ℝ,∀ p,10≤p→
      ContDiff ℝ 2 (k p) ∧ (∀ z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p) := by
  intro Λ
  have h (p : ℝ) (hp : 10≤p) : ∃ k : Joint (Space d)→ℝ,ContDiff ℝ 2 k ∧
      (∀ z,0<k z) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) k := by
    obtain ⟨k,hk,hP,hLaw,_⟩ := VisitActualMovingGainLikelihood.actual_uniform_gain_likelihood
      (grid:=1) F depth hξ history step hp
    exact ⟨k,hk,hP,hLaw⟩
  let k := fun p : ℝ=>if hp : 10≤p then Classical.choose (h p hp) else fun _=>1
  refine ⟨k,?_⟩
  intro p hp
  simpa only [k,dite_eq_left hp] using Classical.choose_spec (h p hp)

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainOldLikelihood.actual
end
end ColdStartV13.V0808GainOldLikelihood
