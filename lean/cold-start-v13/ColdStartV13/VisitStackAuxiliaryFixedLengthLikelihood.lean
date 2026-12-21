import ColdStartV13.VisitActualUniformGainLikelihood

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthLikelihood
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.ComparisonTableTree (Frame)
open scoped ContDiff
noncomputable section

/-- One family selected from the same original refreshed phase before the
length, reduction or array chart. No surrogate law is used at a new s.
Outside the actual p≥10 bracket, values are irrelevant. -/
theorem actual {d rows : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep : ℕ) :
    let Λ := phaseLaw F depth ξ history (jstep+1)
    ∃ k : ℝ→Joint (Space d)→ℝ,∀ p,10≤p →
      ContDiff ℝ 2 (k p) ∧ (∀v,0<k p v) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
        =densityLaw (stdGaussian (Joint (Space d))) (k p) := by
  intro Λ
  have h (p : ℝ) (hp : 10≤p) : ∃ k : Joint (Space d)→ℝ,ContDiff ℝ 2 k ∧ (∀v,0<k v) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
        =densityLaw (stdGaussian (Joint (Space d))) k := by
    obtain ⟨k,hk,hP,hLaw,_⟩ := VisitActualMovingGainLikelihood.actual_uniform_gain_likelihood
      (grid:=1) F depth hξ history jstep hp
    exact ⟨k,hk,hP,hLaw⟩
  let k := fun p : ℝ=>if hp : 10≤p then Classical.choose (h p hp) else fun _=>1
  refine ⟨k,?_⟩
  intro p hp
  simpa only [k,dite_eq_left hp] using Classical.choose_spec (h p hp)

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthLikelihood
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthLikelihood.actual
