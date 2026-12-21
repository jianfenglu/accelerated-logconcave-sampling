import ColdStartV13.ComparisonMixedMoment
import ColdStartV13.PhysicalLengthReplay
import ColdStartV13.StandardAxiomAudit

/-! The genuine finite-step phase replay has a uniform second moment over
all realized histories. This part does not depend on the Fisher envelope. -/
namespace ColdStartV13.ComparisonPhaseBounds
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.ComparisonMomentStep ColdStartV13.PhysicalLengthReplay ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianDirection
open ColdStartV13.ComparisonMixedMoment
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

theorem frozenLength_lower (g₁ g₂ : ℝ) : (1/64:ℝ) ≤ length g₁ g₂ := by
  unfold length ColdStartV13.VisitOuterArithmetic.sampleLength
  linarith only [Real.sqrt_nonneg ((g₁^2+g₂^2)/2/(1+(g₁^2+g₂^2)/2))]

set_option maxHeartbeats 1000000 in
theorem phaseSecondMoment_uniform (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℕ→ℝ×ℝ,
      (∫ z : Phase d, ‖z‖^2 ∂phaseLaw F n ξ h j) ≤ K := by
  obtain ⟨C,hC,hBd⟩ := replay_uniform_growth F n ξ j
  let K := ∫ z : PhysicalTape p n d, ‖C*normEnvelope j z‖^2 ∂noiseTape p n d
  have hUpper : Integrable (fun z : PhysicalTape p n d => ‖C*normEnvelope j z‖^2) (noiseTape p n d) :=
    ((normEnvelope_memLp p n d j).const_mul C).integrable_norm_pow' (p:=2)
  refine ⟨K,integral_nonneg fun _ => sq_nonneg _,fun h => ?_⟩
  let T := fun z : PhysicalTape p n d => phaseReplay F n ξ j (observedLengths h,z)
  have hT : Measurable T := (phaseReplay_measurable F n ξ j).comp (measurable_const.prodMk measurable_id)
  have hLaw : (noiseTape p n d).map T = phaseLaw F n ξ h j := phaseReplayLaw_eq_frozen F n ξ h j
  rw [← hLaw,integral_map hT.aemeasurable (by fun_prop)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hUpper
  exact Eventually.of_forall fun t => by
    have h := hBd (observedLengths h) (fun i _ => sampleLength_small (h i).1 (h i).2) t
    refine pow_le_pow_left₀ (norm_nonneg _) (h.trans ?_) 2
    exact le_abs_self _

end
end ColdStartV13.ComparisonPhaseBounds

#assert_standard_axioms ColdStartV13.ComparisonPhaseBounds.phaseSecondMoment_uniform
