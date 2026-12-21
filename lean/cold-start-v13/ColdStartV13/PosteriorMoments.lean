import ColdStartV13.GibbsCurvature
import ColdStartV13.GaussianGibbsIBP
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Moments for the smooth Gaussian-posterior identity

V13 §3, Eq. (hessian). The Gaussian-convolution library gives the
posterior position L² bound for an arbitrary prior probability law.
A Lipschitz score is an affine perturbation of a zero-preserving
Lipschitz function, so it too is L². Its derivative has uniformly
bounded operator norm; C² regularity guarantees measurability.
The directional integrability statements match the Gaussian Gibbs
integration-by-parts theorem.
-/

namespace ColdStartV13.PosteriorMoments

open MeasureTheory InnerProductSpace ProbabilityTheory
open scoped NNReal
open GaussianConvolution GibbsCurvature
open ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- Bochner moments of the genuine Fréchet derivatives of the prior. -/
structure Moments (F : E → ℝ) (p : Measure E) : Prop where
  probability : IsProbabilityMeasure p
  position : MemLp (id : E → E) 2 p
  score : MemLp (fderiv ℝ F) 2 p
  hessian : Integrable (fderiv ℝ (fderiv ℝ F)) p

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Match exactly the scalar force-coordinate hypothesis of GaussianGibbsIBP. -/
theorem Moments.score_coordinate {F : E → ℝ} {p : Measure E}
    (h : Moments F p) (v : E) : MemLp (fun x => fderiv ℝ F x v) 2 p :=
  h.score.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Match exactly the scalar Hessian-coordinate hypothesis of GaussianGibbsIBP. -/
theorem Moments.hessian_coordinate {F : E → ℝ} {p : Measure E}
    (h : Moments F p) (v w : E) : Integrable (fun x => fderiv ℝ (fderiv ℝ F) x v w) p :=
  ((ContinuousLinearMap.apply ℝ ℝ w).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).integrable_comp h.hessian

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Directional force products are integrable for the actual covariance law. -/
theorem Moments.score_product {F : E → ℝ} {p : Measure E}
    (h : Moments F p) (v w : E) :
    Integrable (fun x => fderiv ℝ F x v * fderiv ℝ F x w) p :=
  (h.score_coordinate v).integrable_mul (h.score_coordinate w)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem lipschitz_memLp_of_id {V : Type*} [NormedAddCommGroup V]
    {p : Measure E} [IsFiniteMeasure p] {f : E → V} {L : ℝ≥0}
    (h : LipschitzWith L f) (hi : MemLp (id : E → E) 2 p) :
    MemLp f 2 p := by
  let g := fun x => f x - f 0
  have hg : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [g, dist_eq_norm, sub_sub_sub_cancel_right] using h.dist_le_mul x y
  have hm := hg.comp_memLp (by simp [g]) hi
  have hc : MemLp (fun _ : E => f 0) 2 p := memLp_const _
  exact (memLp_congr_ae (Filter.Eventually.of_forall
    (fun x => by simp [g, Pi.add_apply]))).mp (hm.add hc)

/-- No polynomial moments of the input prior are required. -/
theorem position_memLp (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (y : E) :
    IsProbabilityMeasure (posterior μ r y) ∧ MemLp (id : E → E) 2 (posterior μ r y) := by
  have hC : 0 < ((Real.sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ E := by positivity
  exact (gaussian_convolution_derivatives μ (sq_pos_of_pos hr) hC).1 y

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pass the paper's gradient Lipschitz assumption to the equivalent
operator-norm Lipschitz assumption on Fréchet derivatives. -/
theorem lipschitz_fderiv_of_gradient {F : E → ℝ} {L : ℝ≥0}
    (h : LipschitzWith L (gradient F)) : LipschitzWith L (fderiv ℝ F) := by
  rw [← toDual_comp_gradient]
  simpa only [one_mul] using ((toDual ℝ E).isometry.lipschitzWith.comp h)

/-- Posterior moment interface assuming only C² and a finite Lipschitz
constant for the prior force. -/
theorem posterior_moments (μ : Measure E) [IsProbabilityMeasure μ] {F : E → ℝ}
    (hF : ContDiff ℝ 2 F) {L : ℝ≥0} (hLip : LipschitzWith L (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y : E) : Moments F (posterior μ r y) := by
  let p := posterior μ r y
  have hp : IsProbabilityMeasure p := (position_memLp μ hr y).1
  have hi : MemLp (id : E → E) 2 p := (position_memLp μ hr y).2
  have hb (x : E) : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ (L : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ hLip
  have hc : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    ((hF.fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuous
  exact ⟨hp, hi, lipschitz_memLp_of_id hLip hi,
    (MemLp.of_bound (p:=1) hc.aestronglyMeasurable _ (Filter.Eventually.of_forall hb)).integrable
      (by norm_num)⟩

/-- Specialize to the normalized Gibbs law without a supplied
normalizer, integration premise, or prior moment. -/
theorem gibbs_posterior_moments {F : E → ℝ}
    (hF : ContDiff ℝ 2 F) {m : ℝ} (hm : 0 < m) (hsc : StrongConvexOn Set.univ m F)
    (x₀ : E) (hmode : ∀ x, F x₀ ≤ F x)
    {L : ℝ≥0} (hLip : LipschitzWith L (gradient F)) {r : ℝ} (hr : 0 < r) (y : E) :
    Integrable (fun x => Real.exp (-F x)) (volume : Measure E) ∧
      Moments F (posterior (gibbs F) r y) := by
  have hi := gibbs_integrable_of_mode hm hsc hF.continuous x₀ hmode
  have hp : IsProbabilityMeasure (gibbs F) := gibbs_probability hi
  exact ⟨hi, posterior_moments (gibbs F) hF (lipschitz_fderiv_of_gradient hLip) hr y⟩

/-- Integration by parts with all moment premises, including posterior
positions and Hessian entries, produced from smooth Lipschitz forces.
Only finiteness of the prior partition remains in this generic version. -/
theorem gibbs_hessian_eq_of_integrable {F : E → ℝ}
    (hF : ContDiff ℝ 2 F) {L : ℝ≥0} (hLip : LipschitzWith L (fderiv ℝ F))
    (hi : Integrable (fun x => Real.exp (-F x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (y v w : E) :
    let μ := gibbs F
    let q := posterior μ r y
    fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) y v w =
      (∫ x, fderiv ℝ (fderiv ℝ F) x v w ∂q) -
      covariance (fun x => fderiv ℝ F x v) (fun x => fderiv ℝ F x w) q := by
  have hp : IsProbabilityMeasure (gibbs F) := gibbs_probability hi
  have h := posterior_moments (gibbs F) hF hLip hr y
  exact GaussianGibbsIBP.smoothedPotential_hessian_eq_hessian_sub_score_covariance
    F hF hi hr y v w h.score_coordinate (h.hessian_coordinate v w)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_scaled {U : E → ℝ} (hD : Differentiable ℝ U) (a : ℝ) (x : E) :
    fderiv ℝ (scaledPotential U a) x = Real.sqrt a • fderiv ℝ U (Real.sqrt a • x) := by
  have h := (hD (Real.sqrt a • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (Real.sqrt a))
  convert h.fderiv using 1
  · rfl
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_scaled_lipschitz {U : E → ℝ} (hD : Differentiable ℝ U)
    (a : ℝ≥0) {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ U)) :
    LipschitzWith (a*L) (fderiv ℝ (scaledPotential U a)) := by
  let s := Real.sqrt (a:ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = (a:ℝ) := Real.sq_sqrt a.coe_nonneg
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, fderiv_scaled hD a x, fderiv_scaled hD a y,
    ← smul_sub, norm_smul, dist_eq_norm, NNReal.coe_mul]
  have hh := hL.norm_sub_le (s • x) (s • y)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs] at hh
  rw [Real.norm_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_left hh hs).trans_eq ?_
  rw [← hs₂]
  ring

/-- The exact v13 second Hessian representation for a genuine C² input
after its hard-branch rescaling. The supplied mode and positive
strong-convexity modulus give the prior normalization, and a
Lipschitz gradient gives all the score/Hessian moments needed by IBP. -/
theorem scaled_gibbs_hessian_eq {U : E → ℝ}
    (hU : ContDiff ℝ 2 U) {m : ℝ} (hm : 0 < m) (hsc : StrongConvexOn Set.univ m U)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x)
    {L : ℝ≥0} (hLip : LipschitzWith L (gradient U)) {a : ℝ} (ha : 0 < a)
    {r : ℝ} (hr : 0 < r) (y v w : E) :
    let F := scaledPotential U a
    let μ := gibbs F
    let q := posterior μ r y
    fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) y v w =
      (∫ x, fderiv ℝ (fderiv ℝ F) x v w ∂q) -
      covariance (fun x => fderiv ℝ F x v) (fun x => fderiv ℝ F x w) q := by
  have hF : ContDiff ℝ 2 (scaledPotential U a) := hU.comp (contDiff_const.smul contDiff_id)
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode hm hsc hU.continuous x₀ hmode)
  have hL := fderiv_scaled_lipschitz (hU.differentiable (by norm_num))
    (⟨a,ha.le⟩ : ℝ≥0) (lipschitz_fderiv_of_gradient hLip)
  exact gibbs_hessian_eq_of_integrable hF hL hZ hr y v w

end
end ColdStartV13.PosteriorMoments
