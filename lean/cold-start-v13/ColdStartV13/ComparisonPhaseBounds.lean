import ColdStartV13.ComparisonPhaseMeasurable
import ColdStartV13.ComparisonPhaseMomentCore
import ColdStartV13.SourceScheduledFisher
import ColdStartV13.HeatScoreEnergy

/-! Genuine position Fisher envelope uniform over all realized length
prefixes, obtained from Gaussian regression plus a finite physical replay
moment. No claim about the dimension or step-count dependence is made. -/
namespace ColdStartV13.ComparisonPhaseBounds
open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ComparisonPhaseMeasurable
open ColdStartV13.HeatEquation ColdStartV13.HeatNoiseScore ColdStartV13.HeatConditionalDissipation
open ColdStartV13.ComparisonMomentStep ColdStartV13.SourcePhaseRetained ColdStartV13.SourcePhaseFisher
open ColdStartV13.SourceScheduledFisher ColdStartV13.HeatScoreEnergy
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianDirection
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.PhysicalLengthReplay ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.RandomLengthDisintegration ColdStartV13.ComparisonMixedMoment
open ColdStartV13.ActualMeanSlope ColdStartV13.ExponentialSquareMoment
open private ColdStartV13.PosteriorMoments.lipschitz_memLp_of_id from ColdStartV13.PosteriorMoments
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {p d : ℕ} {q L : ℝ}

set_option maxHeartbeats 1000000 in
theorem relativeScore_of_model (β : Measure (Phase d)) [IsProbabilityMeasure β]
    (hβ : HasMoment β) {b ξ : ℝ} (hb : (1/64:ℝ) ≤ b) {V : Space d→ℝ}
    (hV : ContDiff ℝ 1 V) {C : NNReal} (hLip : LipschitzWith C (fderiv ℝ V)) :
    let Λ := noisyPhase β b ξ
    (∫ z, ‖retainedPositionScore β b ξ V z‖^2 ∂Λ) ≤
      8192*(∫ g : Space d, ‖g‖^2 ∂stdGaussian (Space d)) +
      4*‖gradient V 0‖^2+4*(C:ℝ)^2*(∫ z : Phase d, ‖z‖^2 ∂Λ) := by
  intro Λ
  have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb
  let ρ := retainedPrior β ξ
  let J := heatJoint ρ.fst ρ.condKernel (b^2)
  let : IsProbabilityMeasure Λ := noisyPhase_probability β b ξ
  have hJ : Λ.map Prod.swap = J := noisyPhase_eq_heatJoint_retained β hb'.le ξ
  have hX : Integrable (Prod.snd : Phase d→Space d) (ρ.fst ⊗ₘ ρ.condKernel) := by
    rw [ρ.disintegrate ρ.condKernel]
    have hM := hasMoment_memLp_two ρ (retainedPrior_hasMoment hβ ξ)
    have hM2 : MemLp (Prod.snd : Phase d→Space d) 2 ρ := by
      refine hM.norm.mono' continuous_snd.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      change ‖z.2‖ ≤ ‖z‖
      exact le_max_right _ _
    exact hM2.integrable (by norm_num)
  obtain ⟨hAbsI,hAbsBd⟩ := retained_score_expected_sq ρ.fst ρ.condKernel (sq_pos_of_pos hb') hX
  let A := fun z : Phase d => logDensityScore (ρ.condKernel z.2) (b^2) z.1
  have hAbsMap : Integrable (fun z => ‖A z‖^2) Λ ∧
      (∫ z, ‖A z‖^2 ∂Λ) ≤ (b^2)⁻¹ * ∫ g : Space d, ‖g‖^2 ∂stdGaussian (Space d) := by
    dsimp only [J] at hJ
    rw [← hJ] at hAbsI hAbsBd
    exact ⟨(integrable_map_measure hAbsI.aestronglyMeasurable measurable_swap.aemeasurable).1 hAbsI,
      (integral_map measurable_swap.aemeasurable hAbsI.aestronglyMeasurable).symm.trans_le hAbsBd⟩
  have hLipG : LipschitzWith C (gradient V) := by
    change LipschitzWith C ((toDual ℝ (Space d)).symm ∘ fderiv ℝ V)
    simpa only [one_mul] using (toDual ℝ (Space d)).symm.isometry.lipschitzWith.comp hLip
  have hΛ2 := hasMoment_memLp_two Λ (noisyPhase_hasMoment hβ b ξ)
  have hGi : Integrable (fun z : Phase d => ‖gradient V z.1‖^2) Λ := by
    have hL : LipschitzWith C (fun z : Phase d => gradient V z.1) := by
      change LipschitzWith C (gradient V ∘ Prod.fst : Phase d→Space d)
      simpa only [mul_one] using hLipG.comp (projection_lipschitz (Space d)).1
    exact (ColdStartV13.PosteriorMoments.lipschitz_memLp_of_id hL hΛ2).integrable_norm_pow' (p:=2)
  have hΛi : Integrable (fun z : Phase d => ‖z‖^2) Λ := hΛ2.integrable_norm_pow' (p:=2)
  have hInt := (noisyPhase_positionFisher_le β hβ hb' ξ hV hLip).2.2.2.1
  have hGbd : ∀ z : Phase d, ‖gradient V z.1‖^2 ≤ 2*‖gradient V 0‖^2+2*(C:ℝ)^2*‖z‖^2 := by
    intro z
    have h := hLipG.dist_le_mul z.1 0
    rw [dist_eq_norm,dist_zero_right] at h
    have hd := (norm_le_norm_sub_add (gradient V z.1) (gradient V 0)).trans (add_le_add_left h _)
    have hx : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
    have hf := pow_le_pow_left₀ (norm_nonneg _) (hd.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hx C.coe_nonneg) _)) 2
    exact hf.trans (by nlinarith only [sq_nonneg ((C:ℝ)*‖z‖-‖gradient V 0‖)])
  have hGintBd : (∫ z : Phase d, ‖gradient V z.1‖^2 ∂Λ) ≤
        2*‖gradient V 0‖^2+2*(C:ℝ)^2*(∫ z : Phase d, ‖z‖^2 ∂Λ) := by
    have hI := integral_mono hGi ((integrable_const _).add (hΛi.const_mul (2*(C:ℝ)^2))) hGbd
    change _ ≤ ∫ z : Phase d, 2*‖gradient V 0‖^2+2*(C:ℝ)^2*‖z‖^2 ∂Λ at hI
    rw [integral_add (integrable_const _) (hΛi.const_mul _),integral_const,probReal_univ,one_smul] at hI
    have he : (∫ z : Phase d, (2*(C:ℝ)^2)*‖z‖^2 ∂Λ) =
         (2*(C:ℝ)^2)*(∫ z : Phase d, ‖z‖^2 ∂Λ) := integral_const_mul _ _
    rwa [he] at hI
  have hSum : (∫ z, ‖retainedPositionScore β b ξ V z‖^2 ∂Λ) ≤
      2*(∫ z, ‖A z‖^2 ∂Λ)+2*(∫ z : Phase d, ‖gradient V z.1‖^2 ∂Λ) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      (hAbsMap.1.const_mul 2) (hGi.const_mul 2)]
    apply integral_mono hInt ((hAbsMap.1.const_mul 2).add (hGi.const_mul 2))
    intro z
    change ‖A z+gradient V z.1‖^2 ≤ 2*‖A z‖^2+2*‖gradient V z.1‖^2
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖A z‖-‖gradient V z.1‖)]
  have hInv : (b^2)⁻¹ ≤ 4096 := by
    have hB := pow_le_pow_left₀ (show 0 ≤ (1/64:ℝ) by norm_num) hb 2
    exact (inv_le_comm₀ (sq_pos_of_pos hb') (show (0:ℝ)<4096 by norm_num)).2 (by nlinarith only [hB])
  have hs := mul_le_mul_of_nonneg_right hInv (integral_nonneg fun _ => sq_nonneg _ :
    0 ≤ ∫ g : Space d, ‖g‖^2 ∂stdGaussian (Space d))
  linarith only [hSum,hAbsMap.2,hGintBd,hs]

set_option maxHeartbeats 1500000 in
theorem actual_parameterFisher_uniform (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {C : NNReal}
    (hLip : LipschitzWith C (fderiv ℝ V)) :
    ∃ M : ℝ, (∀ h : ℕ→ℝ×ℝ,
      parameterFisher F n ξ j V (lengthParameters j h) ≤ M) ∧
      Integrable (parameterFisher F n ξ j V) (lengthParametersLaw j) := by
  obtain ⟨K,hK,hUniform⟩ := phaseSecondMoment_uniform F n ξ (j+1)
  let M := 8192*(∫ g : Space d, ‖g‖^2 ∂stdGaussian (Space d)) +
    4*‖gradient V 0‖^2+4*(C:ℝ)^2*K
  have hM : 0 ≤ M := by
    unfold M
    have hI : 0 ≤ (∫ g : Space d, ‖g‖^2 ∂stdGaussian (Space d)) := integral_nonneg fun _ => sq_nonneg _
    positivity
  have hU (h : ℕ→ℝ×ℝ) : parameterFisher F n ξ j V (lengthParameters j h) ≤ M := by
    let a := lengthParameters j h
    have hB : a.2/2 = length (h j).1 (h j).2 := historyLength_half_eq j h
    have hb : (1/64:ℝ) ≤ a.2/2 := hB ▸ frozenLength_lower _ _
    have hb' : 0 < a.2/2 := lt_of_lt_of_le (by norm_num) hb
    have hP := parameterScore_agrees F n ξ j V a hb'
    unfold parameterFisher
    rw [integral_congr_ae (hP.mono (fun z hz => congrArg (fun x : Space d => ‖x‖^2) hz))]
    have hβ : preNoiseKernel F n ξ j a = scheduledPreNoise F n ξ h j :=
      preNoiseKernel_apply_realized F n ξ j h
    have hβM : HasMoment (preNoiseKernel F n ξ j a) := hβ.symm ▸ scheduledPreNoise_hasMoment F n ξ h j
    rw [parameterPhase_apply]
    refine (relativeScore_of_model _ hβM hb hV hLip).trans ?_
    rw [← parameterPhase_apply]
    have hPhase : parameterPhase F n ξ j a = phaseLaw F n ξ h (j+1) :=
      parameterPhase_apply_realized F n ξ j h
    rw [hPhase]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hUniform h)
      (show 0 ≤ 4*(C:ℝ)^2 by positivity)) _
  refine ⟨M,hU,?_⟩
  refine (integrable_const M).mono' (parameterFisher_measurable F n ξ j hV).aestronglyMeasurable ?_
  have hm : MeasurableSet {a : HistoryLength j | ‖parameterFisher F n ξ j V a‖ ≤ M} :=
    measurableSet_le (parameterFisher_measurable F n ξ j hV).norm measurable_const
  apply (ae_map_iff (lengthParameters_measurable j).aemeasurable hm).2
  exact Eventually.of_forall fun h => by
    have hNonnegative : 0 ≤ parameterFisher F n ξ j V (lengthParameters j h) :=
      integral_nonneg fun _ => sq_nonneg _
    rw [Real.norm_of_nonneg hNonnegative]
    exact hU h

end
end ColdStartV13.ComparisonPhaseBounds


#assert_standard_axioms ColdStartV13.ComparisonPhaseBounds.actual_parameterFisher_uniform
