import ColdStartV13.GaussianConvolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.LinearCombination

open MeasureTheory ProbabilityTheory
open InnerProductSpace

namespace ColdStartV13.GaussianGibbsIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def gibbs (W : E → ℝ) : Measure E :=
  (volume : Measure E).tilted (fun x => -W x)

theorem integral_fderiv_eq_integral_score_mul
    (W g : E → ℝ) (v : E) (hW : Differentiable ℝ W) (hg : Differentiable ℝ g)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hscore : MemLp (fun x => fderiv ℝ W x v) 2 (gibbs W))
    (hg2 : MemLp g 2 (gibbs W))
    (hd : Integrable (fun x => fderiv ℝ g x v) (gibbs W)) :
    (∫ x, fderiv ℝ g x v ∂(gibbs W)) =
      ∫ x, fderiv ℝ W x v * g x ∂(gibbs W) := by
  let e : E → ℝ := fun x => Real.exp (-W x)
  have hq : IsProbabilityMeasure (gibbs W) := isProbabilityMeasure_tilted hZ
  have he (x : E) : HasFDerivAt e (-(e x) • fderiv ℝ W x) x := by
    simpa only [e, Pi.neg_apply, smul_neg, neg_smul] using ((hW x).hasFDerivAt.neg.exp)
  have hf'g_fun : (fun x => fderiv ℝ e x v * g x) =
      (fun x => -(e x * (fderiv ℝ W x v * g x))) := by
    funext x
    rw [(he x).fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  have hI₁ : Integrable (fun x => fderiv ℝ e x v * g x) (volume : Measure E) := by
    rw [hf'g_fun]
    exact ((integrable_tilted_iff hZ _).mp (hscore.integrable_mul hg2)).neg
  have hI₂ : Integrable (fun x => e x * fderiv ℝ g x v) (volume : Measure E) :=
    (integrable_tilted_iff hZ _).mp hd
  have hI₃ : Integrable (fun x => e x * g x) (volume : Measure E) :=
    (integrable_tilted_iff hZ _).mp (hg2.integrable (by norm_num))
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hI₁ hI₂ hI₃
    (fun x _ => (he x).differentiableAt) (fun x _ => hg x)
  rw [hf'g_fun, integral_neg, neg_neg] at h
  have normalizes (f : E → ℝ) :
      (∫ x, f x ∂(gibbs W)) = (∫ x, e x * f x) / (∫ x, e x) := by
    rw [gibbs, integral_tilted, ← integral_div]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    change e x / (∫ x, e x) * f x = e x * f x / (∫ x, e x)
    ring
  rw [normalizes, normalizes, h]

theorem tilted_covariance_score
    (W g : E → ℝ) (v : E) (hW : Differentiable ℝ W) (hg : Differentiable ℝ g)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hscore : MemLp (fun x => fderiv ℝ W x v) 2 (gibbs W))
    (hg2 : MemLp g 2 (gibbs W))
    (hd : Integrable (fun x => fderiv ℝ g x v) (gibbs W)) :
    covariance g (fun x => fderiv ℝ W x v) (gibbs W) =
      ∫ x, fderiv ℝ g x v ∂(gibbs W) := by
  have hq : IsProbabilityMeasure (gibbs W) := isProbabilityMeasure_tilted hZ
  have h0 : (∫ x, fderiv ℝ W x v ∂(gibbs W)) = 0 := by
    symm
    simpa using integral_fderiv_eq_integral_score_mul W (fun _ => 1) v hW
      (differentiable_const 1) hZ hscore (memLp_const 1) (by simp)
  rw [covariance_eq_sub hg2 hscore, h0, mul_zero, sub_zero]
  simpa only [Pi.mul_apply, mul_comm] using (integral_fderiv_eq_integral_score_mul W g v hW hg hZ hscore hg2 hd).symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The algebra joining the two Gibbs integration-by-parts identities.
`t,s` are position coordinates and `b,c` prior score coordinates. -/
theorem second_hessian_of_covariance_identities
    {μ : Measure E} [IsProbabilityMeasure μ]
    {t s b c : E → ℝ} (ht : MemLp t 2 μ) (hs : MemLp s 2 μ)
    (hb : MemLp b 2 μ) (hc : MemLp c 2 μ) (a I H : ℝ)
    (h₁ : covariance t (c + a • s) μ = I)
    (h₂ : covariance c (b + a • t) μ = H) :
    a * I - a^2 * covariance t s μ = H - covariance b c μ := by
  rw [covariance_add_right ht hc (hs.const_smul a), covariance_smul_right] at h₁
  rw [covariance_add_right hc hb (ht.const_smul a), covariance_smul_right,
    covariance_comm c b, covariance_comm c t] at h₂
  linear_combination -a*h₁ + h₂

/-- The second Hessian representation at quadratic precision `a`.
The hypotheses are integrability of the partition, posterior positions
and prior scores in L², and the tested Hessian entry in L¹.
No covariance identity or curvature inequality is assumed. -/
theorem tilted_second_hessian_eq (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (a : ℝ) (y v w : E) :
    let W := fun x : E => F x + (a/2) * ‖x-y‖^2
    let q := gibbs W
    Integrable (fun x => Real.exp (-W x)) (volume : Measure E) →
    MemLp id 2 q →
    (∀ u : E, MemLp (fun x => fderiv ℝ F x u) 2 q) →
    Integrable (fun x => fderiv ℝ (fderiv ℝ F) x v w) q →
    a * inner ℝ v w - a^2 * covarianceBilin q v w =
      (∫ x, fderiv ℝ (fderiv ℝ F) x v w ∂q) -
      covariance (fun x => fderiv ℝ F x v) (fun x => fderiv ℝ F x w) q := by
  intro W q hZ hp hB hH
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hq : IsProbabilityMeasure q := isProbabilityMeasure_tilted hZ
  let T (u : E) : E → ℝ := fun x => inner ℝ u (x-y)
  let B (u : E) : E → ℝ := fun x => fderiv ℝ F x u
  have hT (u : E) : MemLp (T u) 2 q := (hp.sub (memLp_const y)).const_inner u
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hFdd : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have hTd (u x : E) : HasFDerivAt (T u) (innerSL ℝ u) x := by
    simpa only [T, Function.comp_def, id_eq, innerSL_apply_apply, ContinuousLinearMap.comp_id] using
      (innerSL ℝ u).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  have hBd (u x : E) : HasFDerivAt (B u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x (hFdd x).hasFDerivAt
  have hWd (x : E) : HasFDerivAt W
      (fderiv ℝ F x + a • innerSL ℝ (x-y)) x := by
    convert (hFd x).hasFDerivAt.add (((hasFDerivAt_id x).sub_const y).norm_sq.const_mul (a/2))
      using 1
    · rfl
    · ext u
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq]
      ring
  have hWcoord (u : E) : (fun x => fderiv ℝ W x u) = B u + a • T u := by
    funext x
    rw [(hWd x).fderiv]
    simp only [B, T, Pi.add_apply, add_apply, Pi.smul_apply, smul_eq_mul,
      smul_apply, innerSL_apply_apply]
    rw [real_inner_comm (x-y) u]
  have hW (u : E) : MemLp (fun x => fderiv ℝ W x u) 2 q := by
    rw [hWcoord]
    exact (hB u).add ((hT u).const_smul a)
  have hTc : (fun x => fderiv ℝ (T v) x w) = (fun _ : E => inner ℝ v w) := by
    funext x
    rw [(hTd v x).fderiv, innerSL_apply_apply]
  have hBc : (fun x => fderiv ℝ (B w) x v) = (fun x => fderiv ℝ (fderiv ℝ F) x v w) := by
    funext x
    rw [(hBd w x).fderiv]
    rfl
  have hlin := tilted_covariance_score W (T v) w (fun x => (hWd x).differentiableAt)
    (fun x => (hTd v x).differentiableAt) hZ (hW w) (hT v) (by rw [hTc]; exact integrable_const _)
  have hscore := tilted_covariance_score W (B w) v (fun x => (hWd x).differentiableAt)
    (fun x => (hBd w x).differentiableAt) hZ (hW v) (hB w) (by rwa [hBc])
  rw [hWcoord, hTc, integral_const, probReal_univ, one_smul] at hlin
  rw [hWcoord, hBc] at hscore
  have hcov : covariance (T v) (T w) q = covarianceBilin q v w := by
    have hpv (u : E) : Integrable (fun x => inner ℝ u x) q :=
      (hp.const_inner u).integrable (by norm_num)
    rw [covarianceBilin_apply_eq_cov hp]
    simp only [T, inner_sub_right, covariance_sub_const_left (hpv v),
      covariance_sub_const_right (hpv w)]
  rw [← hcov]
  exact second_hessian_of_covariance_identities (hT v) (hT w) (hB v) (hB w) _ _ _
    hlin hscore

theorem posterior_eq_gibbs_precision (F : E → ℝ)
    (hZ : Integrable (fun x => Real.exp (-F x)) (volume : Measure E))
    (r : ℝ) (y : E) :
    GaussianConvolution.posterior (gibbs F) r y =
      gibbs (fun x => F x + ((r^2)⁻¹/2) * ‖x-y‖^2) := by
  unfold GaussianConvolution.posterior gibbs
  rw [tilted_tilted hZ]
  congr 1
  funext x
  change -F x + -(‖x-y‖^2)/(2*r^2) = -(F x + ((r^2)⁻¹/2) * ‖x-y‖^2)
  by_cases hr : r = 0
  · simp [hr]
  · field_simp
    ring

/-- For an integrable smooth Gibbs prior, the second Hessian representation
holds for the actual explicit posterior tilt. The posterior position L²
condition is discharged by Gaussian moment regularization. -/
theorem smoothedPotential_hessian_eq_hessian_sub_score_covariance
    (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (hZ : Integrable (fun x => Real.exp (-F x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (y v w : E) :
    let μ := gibbs F
    let q := GaussianConvolution.posterior μ r y
    (∀ u : E, MemLp (fun x => fderiv ℝ F x u) 2 q) →
    Integrable (fun x => fderiv ℝ (fderiv ℝ F) x v w) q →
    fderiv ℝ (fderiv ℝ (GaussianConvolution.smoothedPotential μ r)) y v w =
      (∫ x, fderiv ℝ (fderiv ℝ F) x v w ∂q) -
      covariance (fun x => fderiv ℝ F x v) (fun x => fderiv ℝ F x w) q := by
  intro μ q hB hH
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let a : ℝ := (r^2)⁻¹
  let W : E → ℝ := fun x => F x + a/2 * ‖x-y‖^2
  have hW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E) := by
    have hWc : Continuous W := hF.continuous.add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    refine hZ.mono' (Real.continuous_exp.comp hWc.neg).measurable.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hx : 0 ≤ a/2 * ‖x-y‖^2 := by dsimp [a]; positivity
    dsimp only [W]
    linarith
  have hq : q = gibbs W := posterior_eq_gibbs_precision F hZ r y
  have hp : MemLp id 2 q :=
    ((Reuse.Samplinglib.GaussianConvolutionRegularity.gaussian_convolution_derivatives
      μ (sq_pos_of_pos hr) zero_lt_one).1 y).2
  have hsecond := tilted_second_hessian_eq F hF a y v w hW (hq ▸ hp) (hq ▸ hB) (hq ▸ hH)
  rw [GaussianConvolution.posterior_hessian_eq μ hr, ← hq] at *
  simpa only [a, inv_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using hsecond

end ColdStartV13.GaussianGibbsIBP
