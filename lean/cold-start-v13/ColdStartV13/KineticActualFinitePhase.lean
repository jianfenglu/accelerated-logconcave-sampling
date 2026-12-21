import ColdStartV13.KineticSmoothedPhaseEntropy
import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.KineticSourceHistorySupport
import ColdStartV13.ComparisonPhaseMomentCore

/-! Uniform finite output phase KL from the actual positive Gaussian
refresh and positive position variance, independently of pre-noise KL. -/
namespace ColdStartV13.KineticActualFinitePhase
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ActualMeanSlope
open ColdStartV13.ComparisonMomentStep ColdStartV13.ComparisonMixedMoment
open ColdStartV13.KineticSourcePhaseClock
open ColdStartV13.KineticActualHistoryAveraging ColdStartV13.ComparisonPhaseBounds
open ColdStartV13.KineticSmoothedPhaseEntropy ColdStartV13.KineticSourceHistoryParam
open ColdStartV13.HeatEquation
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail ColdStartV13.ExactLMCMixing
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

theorem actual_output_phase_entropy_uniform (F : Frame p q L (Space d)) (n : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {M : NNReal}
    (hVL : LipschitzWith M (fderiv ℝ V)) (hIV : Integrable (fun x => Real.exp (-V x)) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ k ∂pastLaw (j+1),
      sourcePhaseEntropy F n ξ (j+1) (gibbs V) k ≤ ENNReal.ofReal C := by
  obtain ⟨T,hT,hUni⟩ := phaseSecondMoment_uniform F n ξ (j+1)
  let a : ℝ := (1/64)^2
  let t := ξ/(1+ξ)
  let K := ‖V 0‖+‖fderiv ℝ V 0‖+(M:ℝ)
  let R := |Real.log (prefactor (Space d) a)|+|Real.log (partition V)|+2*K
  let R₀ := |Real.log (prefactor (Space d) t)|+|Real.log (partition (quadratic (E:=Space d) 1))|+2
  let C := R+R₀+(2*K+2)*T
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨C,by unfold C R R₀; positivity,?_⟩
  filter_upwards [past_scalar_supported (j+1)] with k hk
  obtain ⟨h,hh⟩ := supported_prefix_realizes (j+1) k hk
  let β := actualShiftedPhase F n ξ h j
  let b := length (h j).1 (h j).2
  let : IsProbabilityMeasure β := actualShiftedPhase_probability F n ξ h j
  have hb : (1/64:ℝ) ≤ b := frozenLength_lower _ _
  have hb0 : 0 ≤ b := (by norm_num : (0:ℝ) ≤ 1/64).trans hb
  have hab : a ≤ b^2 := pow_le_pow_left₀ (by norm_num) hb _
  have hP : MemLp (id : Space d×Space d→Space d×Space d) 2 (noisyPhase β b ξ) :=
    hasMoment_memLp_two _ (phaseLaw_hasMoment F n ξ h (j+1)).2
  have hBound := noisy_phase_kl_bound β hξ hb0 (show 0<a by norm_num [a]) hab hV hVL hIV hP
  rw [← hh,sourcePhaseEntropy,pastKernel_eq_frozenPhase]
  have hSrc : phaseLaw F n ξ h (j+1) = noisyPhase β b ξ := rfl
  rw [hSrc]
  refine hBound.trans (ENNReal.ofReal_le_ofReal ?_)
  change R+R₀+(2*K+2)*(∫ z, ‖z‖^2 ∂noisyPhase β b ξ) ≤ C
  rw [← hSrc]
  have hBnd := mul_le_mul_of_nonneg_left (hUni h) (show 0 ≤ 2*K+2 by positivity)
  unfold C
  linarith only [hBnd]

theorem actual_output_phase_entropy_integrated_finite (F : Frame p q L (Space d)) (n : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {M : NNReal}
    (hVL : LipschitzWith M (fderiv ℝ V)) (hIV : Integrable (fun x => Real.exp (-V x)) volume) :
    (∫⁻ k, sourcePhaseEntropy F n ξ (j+1) (gibbs V) k ∂pastLaw (j+1)) ≠ ⊤ := by
  obtain ⟨C,_,hC⟩ := actual_output_phase_entropy_uniform F n hξ j hV hVL hIV
  apply ne_top_of_le_ne_top _ (lintegral_mono_ae hC)
  rw [lintegral_const,measure_univ,mul_one]
  exact ENNReal.ofReal_ne_top

end
end ColdStartV13.KineticActualFinitePhase

#print axioms ColdStartV13.KineticActualFinitePhase.actual_output_phase_entropy_integrated_finite

#assert_standard_axioms ColdStartV13.KineticActualFinitePhase.actual_output_phase_entropy_uniform
#assert_standard_axioms ColdStartV13.KineticActualFinitePhase.actual_output_phase_entropy_integrated_finite
#print axioms ColdStartV13.KineticActualFinitePhase.actual_output_phase_entropy_uniform
