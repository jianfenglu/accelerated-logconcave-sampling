import ColdStartV13.ApproxLMCTransfer
import ColdStartV13.ObservationLaw

/-!
# The exact Gaussian smoothing conversion used in the terminal decoder

This argument applies to any actual coupling, not to a formal numerical
Wasserstein placeholder. Observation-law recovery is an exact property
of the canonical unit-variance posterior.
-/

namespace ColdStartV13.ModerateDecoderGaussian

open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.ApproxLMCTransfer ColdStartV13.TVTransfer ColdStartV13.GaussianPosterior
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X]

def smooth (μ : Measure E) (s : ℝ) : Measure E :=
  (μ.prod (stdGaussian E)).map (fun w : E×E => w.1+s • w.2)

theorem smooth_probability (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ) :
    IsProbabilityMeasure (smooth μ s) := by
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
  infer_instance

theorem smooth_eq_comp (μ : Measure E) [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 ≤ s) :
    smooth μ s = gaussianStep (id : E → E) (s^2) ∘ₘ μ := by
  let : IsMarkovKernel (gaussianStep (id : E → E) (s^2)) :=
    gaussianStep_markov id measurable_id (s^2)
  rw [← Measure.snd_compProd,← gaussianJoint_eq_compProd _ _ measurable_id]
  unfold gaussianJoint Measure.snd
  rw [Measure.map_map measurable_snd (by fun_prop),Real.sqrt_sq hs]
  rfl

theorem smooth_map_eq_joint_snd (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X → E) (ha : Measurable a) {s : ℝ} (hs : 0 ≤ s) :
    smooth (μ.map a) s = (gaussianJoint μ a (s^2)).snd := by
  have h := Measure.map_prod_map μ (stdGaussian E) ha measurable_id
  rw [Measure.map_id] at h
  unfold smooth gaussianJoint Measure.snd
  rw [h,Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map measurable_snd (by fun_prop),Real.sqrt_sq hs]
  rfl

theorem gaussian_coupled_smoothing (μ : Measure X) [IsProbabilityMeasure μ]
    (a b : X → E) (ha : Measurable a) (hb : Measurable b) {s : ℝ} (hs : 0 < s)
    (hI : Integrable (fun w => ‖a w-b w‖^2) μ) :
    eventTV (smooth (μ.map a) s) (smooth (μ.map b) s) ≤
      Real.sqrt (∫ w, ‖a w-b w‖^2 ∂μ)/(2*s) := by
  let A := gaussianJoint μ a (s^2)
  let B := gaussianJoint μ b (s^2)
  let : IsMarkovKernel (gaussianStep a (s^2)) := gaussianStep_markov a ha (s^2)
  let : IsMarkovKernel (gaussianStep b (s^2)) := gaussianStep_markov b hb (s^2)
  let : IsProbabilityMeasure A := by unfold A; rw [gaussianJoint_eq_compProd _ _ ha]; infer_instance
  let : IsProbabilityMeasure B := by unfold B; rw [gaussianJoint_eq_compProd _ _ hb]; infer_instance
  have hJ : klDiv A B = ENNReal.ofReal ((∫ w, ‖a w-b w‖^2 ∂μ)/(2*s^2)) :=
    gaussianJoint_kl μ a b ha hb (sq_pos_of_pos hs) hI
  have hM : 0 ≤ ∫ w, ‖a w-b w‖^2 ∂μ := integral_nonneg (fun w => sq_nonneg _)
  have hTV := eventTV_le_sqrt_of_klDiv_le (by positivity : 0 ≤ (∫ w, ‖a w-b w‖^2 ∂μ)/(2*s^2)) hJ.le
  rw [smooth_map_eq_joint_snd μ a ha hs.le,smooth_map_eq_joint_snd μ b hb hs.le]
  refine ((eventTV_map_le Prod.snd measurable_snd A B).trans hTV).trans_eq ?_
  rw [div_div,show (2*s^2)*2 = (2*s)^2 by ring,
    Real.sqrt_div hM,Real.sqrt_sq (by positivity : 0 ≤ 2*s)]

/-- In particular this realizes the paper's (W_2/(2s)) inequality at
every certified quadratic coupling, without requiring an optimizer. -/
theorem coupling_decoder_bound (μ ν : Measure E) (γ : Measure (E × E)) [IsProbabilityMeasure γ]
    (ha : γ.fst = μ) (hb : γ.snd = ν) {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hI : Integrable (fun w : E×E => ‖w.1-w.2‖^2) γ)
    (hcost : (∫ w : E×E, ‖w.1-w.2‖^2 ∂γ) ≤ (s^2*M)^2) :
    eventTV (smooth μ s) (smooth ν s) ≤ s*M/2 := by
  have ht := gaussian_coupled_smoothing γ Prod.fst Prod.snd measurable_fst measurable_snd hs hI
  change eventTV (smooth γ.fst s) (smooth γ.snd s) ≤ _ at ht
  rw [ha,hb] at ht
  apply ht.trans
  have hh := Real.sqrt_le_sqrt hcost
  rw [Real.sqrt_sq (by positivity : 0 ≤ s^2*M)] at hh
  exact (div_le_div_of_nonneg_right hh (by positivity)).trans_eq (by field_simp)

def observation (μ : Measure E) : Measure E := smooth μ 1

theorem exact_decoder_equilibrium (π : Measure E) [IsProbabilityMeasure π] :
    posteriorKernel π 1 ∘ₘ observation π = π :=
  posterior_mix_recovers_prior π one_pos

end
end ColdStartV13.ModerateDecoderGaussian
