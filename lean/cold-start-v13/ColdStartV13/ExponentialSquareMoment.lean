import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Gaussian exponential moments through deterministic transformations

This module transfers the exponential-square-moment property under
linearly growing measurable maps and through arbitrary couplings.
No mutual independence or smoothness of the map is needed. -/
namespace ColdStartV13.ExponentialSquareMoment
open MeasureTheory Filter ProbabilityTheory
noncomputable section
variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace Ω]

def HasMoment (μ : Measure E) : Prop :=
  ∃ a : ℝ, 0 < a ∧ Integrable (fun x => Real.exp (a*‖x‖^2)) μ

omit [BorelSpace E] in
theorem map_of_linear_growth {μ : Measure E} {f : E → F} (hf : Measurable f)
    (hμ : HasMoment μ) {C : ℝ} (hg : ∀ x, ‖f x‖ ≤ C*(1+‖x‖)) :
    HasMoment (μ.map f) := by
  obtain ⟨a,ha,hInt⟩ := hμ
  let b := a/(2*(1+C^2))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbC : (2*C^2)*b ≤ a := by
    dsimp only [b]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < (2:ℝ)*(1+C^2) by positivity)).2
    nlinarith only [ha]
  refine ⟨b,hb,?_⟩
  have hmeas : Measurable (fun z : F => Real.exp (b*‖z‖^2)) :=
    Real.continuous_exp.measurable.comp (by fun_prop)
  apply (integrable_map_measure hmeas.aestronglyMeasurable hf.aemeasurable).2
  refine (hInt.const_mul (Real.exp a)).mono' (hmeas.comp hf).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := pow_le_pow_left₀ (norm_nonneg _) (hg x) 2
  rw [mul_pow] at h
  have h1 : (1+‖x‖)^2 ≤ 2+2*‖x‖^2 := by nlinarith only [sq_nonneg (1-‖x‖)]
  have h2 : ‖f x‖^2 ≤ C^2*(2+2*‖x‖^2) :=
    h.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
  calc
    b*‖f x‖^2 ≤ b*(C^2*(2+2*‖x‖^2)) := mul_le_mul_of_nonneg_left h2 hb.le
    _ = ((2*C^2)*b)*(1+‖x‖^2) := by ring
    _ ≤ a*(1+‖x‖^2) := mul_le_mul_of_nonneg_right hbC (by positivity)
    _ = a+a*‖x‖^2 := by ring

theorem map_coupled_pair {μ : Measure Ω} {f : Ω → E} {g : Ω → F}
    (hf : Measurable f) (hg : Measurable g) (hfM : HasMoment (μ.map f))
    (hgM : HasMoment (μ.map g)) :
    HasMoment (μ.map (fun q => (f q,g q))) := by
  obtain ⟨a,ha,hfI⟩ := hfM
  obtain ⟨b,hb,hgI⟩ := hgM
  have hfI' : Integrable (fun q => Real.exp (a*‖f q‖^2)) μ :=
    (integrable_map_measure (by fun_prop) hf.aemeasurable).1 hfI
  have hgI' : Integrable (fun q => Real.exp (b*‖g q‖^2)) μ :=
    (integrable_map_measure (by fun_prop) hg.aemeasurable).1 hgI
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  refine ⟨c,hc,?_⟩
  have hfg : Measurable (fun q => (f q,g q)) := hf.prodMk hg
  have hm₁ : Measurable (fun z : E × F => ‖z.1‖) := continuous_norm.measurable.comp measurable_fst
  have hm₂ : Measurable (fun z : E × F => ‖z.2‖) := continuous_norm.measurable.comp measurable_snd
  have hm : Measurable (fun z : E × F => max ‖z.1‖ ‖z.2‖) := hm₁.max hm₂
  have hmeas : Measurable (fun z : E × F => Real.exp (c*‖z‖^2)) :=
    (show Continuous (fun t : ℝ => Real.exp (c*t^2)) by fun_prop).measurable.comp hm
  apply (integrable_map_measure hmeas.aestronglyMeasurable hfg.aemeasurable).2
  refine (hfI'.add hgI').mono' (hmeas.comp hfg).aestronglyMeasurable ?_
  filter_upwards with q
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_nonneg _)]
  change Real.exp (c * (max ‖f q‖ ‖g q‖)^2) ≤ _
  rcases le_total ‖f q‖ ‖g q‖ with h|h
  · rw [max_eq_right h]
    calc
      _ ≤ Real.exp (b*‖g q‖^2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      _ ≤ _ := le_add_of_nonneg_left (Real.exp_nonneg _)
  · rw [max_eq_left h]
    calc
      _ ≤ Real.exp (a*‖f q‖^2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      _ ≤ _ := le_add_of_nonneg_right (Real.exp_nonneg _)

theorem of_gaussian [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] (μ : Measure E) [IsGaussian μ] :
    HasMoment μ := IsGaussian.exists_integrable_exp_sq μ

theorem map_lipschitz {μ : Measure E} {f : E → F} {L : NNReal}
    (hf : LipschitzWith L f) (hμ : HasMoment μ) : HasMoment (μ.map f) := by
  apply map_of_linear_growth hf.continuous.measurable hμ (C:=(L:ℝ)+‖f 0‖)
  intro x
  have h₁ := hf.dist_le_mul x 0
  rw [dist_eq_norm,dist_zero_right] at h₁
  have h₂ := norm_sub_le (f x-f 0) (-f 0)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h₂
  have hL : 0 ≤ (L:ℝ) := L.coe_nonneg
  nlinarith only [h₁,h₂,hL,norm_nonneg (f 0),mul_nonneg (norm_nonneg (f 0)) (norm_nonneg x)]

end
end ColdStartV13.ExponentialSquareMoment
