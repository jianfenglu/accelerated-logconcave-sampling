import ColdStartV13.PosteriorMoments
import Mathlib.Analysis.Convex.Deriv
import AutoSamplingTheory.TechnicalLemmas.FunctionalInequalities.GibbsLinearCovarianceUpper

/-!
# Gaussian posterior curvature for a smooth, uniformly curved Gibbs prior

The actual position covariance bound uses the audited Samplinglib Gibbs
variance theorem, not a covariance inequality assumed as a hypothesis.
This is the C²-prior ingredient for the v13 §3 Gaussian curvature argument.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal

namespace ColdStartV13.SmoothGibbsCurvature

open GibbsCurvature GaussianConvolution CurvatureBridge

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def tiltedPotential (F : E → ℝ) (p : ℝ) (y : E) : E → ℝ :=
  fun x => F x + (p/2) * ‖x-y‖^2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tilted_contDiff {F : E → ℝ} (hF : ContDiff ℝ 2 F) (p : ℝ) (y : E) :
    ContDiff ℝ 2 (tiltedPotential F p y) :=
  hF.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tilted_fderiv {F : E → ℝ} (hF : Differentiable ℝ F) (p : ℝ) (y x : E) :
    fderiv ℝ (tiltedPotential F p y) x = fderiv ℝ F x + p • innerSL ℝ (x-y) := by
  have h : HasFDerivAt (tiltedPotential F p y)
      (fderiv ℝ F x + p • innerSL ℝ (x-y)) x := by
    convert (hF x).hasFDerivAt.add (((hasFDerivAt_id x).sub_const y).norm_sq.const_mul (p/2))
      using 1
    · rfl
    · ext u
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq]
      ring
  exact h.fderiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tilted_hessian {F : E → ℝ} (hF : ContDiff ℝ 2 F) (p : ℝ) (y x v w : E) :
    fderiv ℝ (fderiv ℝ (tiltedPotential F p y)) x v w =
      fderiv ℝ (fderiv ℝ F) x v w + p * inner ℝ v w := by
  rw [show fderiv ℝ (tiltedPotential F p y) =
    (fun z => fderiv ℝ F z + p • innerSL ℝ (z-y)) from
      funext (tilted_fderiv (hF.differentiable (by norm_num)) p y)]
  let J : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ
  have hq : HasFDerivAt (fun z => J (z-y)) J x := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      J.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  have hd := (hF.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have hh : HasFDerivAt (fun z => fderiv ℝ F z + p • innerSL ℝ (z-y))
      (fderiv ℝ (fderiv ℝ F) x + p • J) x :=
    (hd x).hasFDerivAt.add (hq.const_smul p)
  rw [hh.fderiv]
  rfl

private theorem tilted_integrable {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hI : Integrable (fun x => Real.exp (-F x)) (volume : Measure E))
    {p : ℝ} (hp : 0 ≤ p) (y : E) :
    Integrable (fun x => Real.exp (-tiltedPotential F p y x)) (volume : Measure E) := by
  refine hI.mono' (Real.continuous_exp.comp (tilted_contDiff hF p y).continuous.neg).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (le_add_of_nonneg_right (by positivity : 0 ≤ (p/2)*‖x-y‖^2))

/-- Genuine posterior coordinate covariance upper at any positive Gaussian radius.
Both Hessian hypotheses of the imported C² Gibbs variance theorem are proved for
the actual tilted potential; its normalizer and position L² are constructed. -/
theorem position_covariance_upper {F : E → ℝ} {α β r : ℝ}
    (hF : ContDiff ℝ 2 F) (hα : 0 < α) (hαβ : α ≤ β) (hH : HessianBounds F α β)
    (hI : Integrable (fun x => Real.exp (-F x)) (volume : Measure E))
    (hr : 0 < r) (y v : E) :
    covarianceBilin (posterior (gibbs F) r y) v v ≤ ‖v‖^2 / (α + (r^2)⁻¹) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
  let p : ℝ := (r^2)⁻¹
  have hp : 0 < p := by unfold p; positivity
  let W := tiltedPotential F p y
  have hW := tilted_contDiff hF p y
  have hIW := tilted_integrable hF hI hp.le y
  have hpost : posterior (gibbs F) r y = gibbs W :=
    GaussianGibbsIBP.posterior_eq_gibbs_precision F hI r y
  have hX : MemLp (id : E → E) 2 (gibbs W) :=
    hpost ▸ (PosteriorMoments.position_memLp (gibbs F) hr y).2
  have hbounds : HessianBounds W (α+p) (β+p) := by
    intro x u
    rw [tilted_hessian hF p y x u u, real_inner_self_eq_norm_sq, add_mul, add_mul]
    constructor <;> linarith only [(hH x u).1, (hH x u).2]
  rw [hpost]
  exact AutoSamplingTheory.TechnicalLemmas.FunctionalInequalities.GibbsLinearCovarianceUpper.gibbs_linear_covariance_upper
    W hW hIW (partition_pos hW.continuous hIW) (α+p) (β+p) (add_pos hα hp)
    (by linarith only [hαβ]) (fun x u => (hbounds x u).1) (fun x u => (hbounds x u).2) hX v

/-- Sharp curvature lower bound: a Gaussian with variance `r^2` changes a
lower Hessian constant α into α/(1+αr²). -/
theorem smoothed_hessian_lower {F : E → ℝ} {α β r : ℝ}
    (hF : ContDiff ℝ 2 F) (hα : 0 < α) (hαβ : α ≤ β) (hH : HessianBounds F α β)
    (hI : Integrable (fun x => Real.exp (-F x)) (volume : Measure E))
    (hr : 0 < r) (y v : E) :
    (α / (1 + α*r^2))*‖v‖^2 ≤
      fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs F) r)) y v v := by
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
  rw [posterior_hessian_eq (gibbs F) hr, real_inner_self_eq_norm_sq]
  have hm : 0 < α+(r^2)⁻¹ := by positivity
  have ha : 0 < 1+α*r^2 := by positivity
  calc
    (α / (1+α*r^2))*‖v‖^2 =
        (r^2)⁻¹ * ‖v‖^2 - (r^4)⁻¹ * (‖v‖^2/(α + (r^2)⁻¹)) := by
      field_simp [hr.ne', hm.ne', ha.ne']
      ring
    _ ≤ _ :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left
        (position_covariance_upper hF hα hαβ hH hI hr y v) (by positivity)) _

/-- Sharp Hessian upper using the same posterior: in a direction `v`,
the variance of prior score minus β times position is nonnegative.
Use the elementary Gibbs score-position identity to combine this
with the second Gaussian-posterior Hessian identity. -/
theorem smoothed_hessian_upper {F : E → ℝ} {β r : ℝ} {L : ℝ≥0}
    (hF : ContDiff ℝ 2 F) (hβ : 0 ≤ β) (hL : LipschitzWith L (fderiv ℝ F))
    (hH : ∀ x v, fderiv ℝ (fderiv ℝ F) x v v ≤ β*‖v‖^2)
    (hI : Integrable (fun x => Real.exp (-F x)) (volume : Measure E))
    (hr : 0 < r) (y v : E) :
    fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs F) r)) y v v ≤
      (β / (1+β*r^2))*‖v‖^2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
  let p : ℝ := (r^2)⁻¹
  let W := tiltedPotential F p y
  let q := posterior (gibbs F) r y
  have hM := PosteriorMoments.posterior_moments (gibbs F) hF hL hr y
  let : IsProbabilityMeasure q := hM.probability
  let T : E → ℝ := fun x => inner ℝ v (x-y)
  let B : E → ℝ := fun x => fderiv ℝ F x v
  have hT : MemLp T 2 q := (hM.position.sub (memLp_const y)).const_inner v
  have hB : MemLp B 2 q := hM.score_coordinate v
  have hpost : q = GaussianGibbsIBP.gibbs W := GaussianGibbsIBP.posterior_eq_gibbs_precision F hI r y
  have hWc : (fun x => fderiv ℝ W x v) = B + p • T := by
    funext x
    rw [tilted_fderiv (hF.differentiable (by norm_num)) p y x]
    simp only [B, T, Pi.add_apply, add_apply, Pi.smul_apply, smul_eq_mul,
      smul_apply, innerSL_apply_apply, real_inner_comm (x-y) v]
  have hWS : MemLp (fun x => fderiv ℝ W x v) 2 q :=
    hWc ▸ hB.add (hT.const_smul p)
  have hTd (x : E) : HasFDerivAt T (innerSL ℝ v) x := by
    simpa only [T, Function.comp_def, id_eq, innerSL_apply_apply, ContinuousLinearMap.comp_id] using
      (innerSL ℝ v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  have hTc : (fun x => fderiv ℝ T x v) = (fun _ : E => ‖v‖^2) := by
    funext x
    rw [(hTd x).fderiv, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hIq := tilted_integrable hF hI (show 0 ≤ p from inv_nonneg.mpr (sq_nonneg r)) y
  let : IsProbabilityMeasure (GaussianGibbsIBP.gibbs W) := gibbs_probability hIq
  have hcross := GaussianGibbsIBP.tilted_covariance_score W T v
    ((tilted_contDiff hF p y).differentiable (by norm_num))
    (fun x => (hTd x).differentiableAt) hIq (hpost ▸ hWS) (hpost ▸ hT)
    (by rw [hTc]; exact integrable_const _)
  have hcross' : covariance T B q + p * covariance T T q = ‖v‖^2 := by
    rw [hWc, hTc, ← hpost, integral_const, probReal_univ, one_smul,
      covariance_add_right hT hB (hT.const_smul p), covariance_smul_right] at hcross
    exact hcross
  have hcov : covariance T T q = covarianceBilin q v v := by
    have hv : Integrable (fun x => inner ℝ v x) q :=
      (hM.position.const_inner v).integrable (by norm_num)
    rw [covarianceBilin_apply_eq_cov (show MemLp id 2 q from hM.position)]
    simp only [T, inner_sub_right, covariance_sub_const_left hv, covariance_sub_const_right hv]
  have hnon : 0 ≤ covariance (B - β • T) (B - β • T) q := by
    rw [covariance_self (hB.sub (hT.const_smul β)).aemeasurable]
    exact variance_nonneg _ _
  rw [covariance_sub_sub hB (hT.const_smul β) hB (hT.const_smul β),
    covariance_smul_right, covariance_smul_left, covariance_smul_left, covariance_smul_right,
    covariance_comm B T] at hnon
  let H := fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs F) r)) y v v
  have h₁ : H = p*‖v‖^2 - p^2*covariance T T q := by
    rw [hcov]
    dsimp only [H, p, q]
    rw [posterior_hessian_eq (gibbs F) hr, real_inner_self_eq_norm_sq]
    simp only [inv_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide]
  have h₂ : H ≤ β*‖v‖^2 - covariance B B q := by
    have hidentity := PosteriorMoments.gibbs_hessian_eq_of_integrable hF hL hI hr y v v
    change H = (∫ x, fderiv ℝ (fderiv ℝ F) x v v ∂q) - covariance B B q at hidentity
    rw [hidentity]
    apply sub_le_sub_right
    calc
      (∫ x, fderiv ℝ (fderiv ℝ F) x v v ∂q) ≤ ∫ _x, β*‖v‖^2 ∂q :=
        integral_mono (hM.hessian_coordinate v v) (integrable_const _) (fun x => hH x v)
      _ = β*‖v‖^2 := by rw [integral_const, probReal_univ, one_smul]
  have hp : 0 < p := inv_pos.mpr (sq_pos_of_pos hr)
  have hpβ : 0 < p + β := by positivity
  have hsharp : (p+β)*H ≤ β*p*‖v‖^2 := by
    have hsub : (p+β)*‖v‖^2 ≤ (p+β)^2 * covariance T T q := by
      linear_combination (norm := (ring_nf; exact le_rfl)) hnon + h₂ - h₁ - 2*β*hcross'
    rw [h₁]
    refine le_of_mul_le_mul_left ?_ hpβ
    linear_combination (norm := (ring_nf; exact le_rfl)) p^2 * hsub
  change H ≤ _
  calc
    H ≤ β*p/(p+β)*‖v‖^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpβ]
      convert hsharp using 1
      ring
    _ = (β/(1+β*r^2))*‖v‖^2 := by
      have hden : 0 < 1+β*r^2 := by positivity
      dsimp [p] at hpβ ⊢
      field_simp [hr.ne', hpβ.ne', hden.ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_lipschitz {F : E → ℝ} {α β : ℝ}
    (hF : ContDiff ℝ 2 F) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hH : HessianBounds F α β) :
    LipschitzWith (⟨β, hβ⟩ : ℝ≥0) (fderiv ℝ F) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable_one
  intro x
  let Q := fderiv ℝ (fderiv ℝ F) x
  have hsym (u v : E) : Q u v = Q v u :=
    (hF.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq u v
  have hunit (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖Q u v‖ ≤ β := by
    have he : Q (u+v) (u+v) - Q (u-v) (u-v) = 4*Q u v := by
      simp only [map_add, map_sub, add_apply, sub_apply, hsym v u]
      ring
    have hn := parallelogram_law_with_norm ℝ u v
    rw [hu, hv] at hn
    have h₁ : 0 ≤ Q (u+v) (u+v) := (by positivity : 0 ≤ α*‖u+v‖^2).trans (hH x (u+v)).1
    have h₂ : 0 ≤ Q (u-v) (u-v) := (by positivity : 0 ≤ α*‖u-v‖^2).trans (hH x (u-v)).1
    have h₃ := (hH x (u+v)).2
    have h₄ := (hH x (u-v)).2
    change Q (u+v) (u+v) ≤ _ at h₃
    change Q (u-v) (u-v) ≤ _ at h₄
    have hb := congrArg (β*·) hn
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [he, h₁, h₂, h₃, h₄, hb]
  change ‖Q‖ ≤ β
  apply ContinuousLinearMap.opNorm_le_bound _ hβ
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hun := norm_pos_iff.mpr hu
  have hvn := norm_pos_iff.mpr hv
  have h := hunit (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
    (by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hun.ne'])
    (by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hvn.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg
    (inv_nonneg.mpr (norm_nonneg _))] at h
  calc
    ‖Q u v‖ = ‖u‖ * ‖v‖ * (‖v‖⁻¹ * (‖u‖⁻¹ * ‖Q u v‖)) := by
      field_simp [hun.ne', hvn.ne']
    _ ≤ ‖u‖ * ‖v‖ * β := mul_le_mul_of_nonneg_left h (by positivity)
    _ = β * ‖u‖ * ‖v‖ := by ring

/-- The true covariance Hessian bounds for every smooth, uniformly curved
potential with a finite partition. No Lipschitz or moment assumption is added. -/
theorem smooth_gibbs_bounds {F : E → ℝ} {α β r : ℝ}
    (hF : ContDiff ℝ 2 F) (hα : 0 < α) (hαβ : α ≤ β) (hH : HessianBounds F α β)
    (hI : Integrable (fun x => Real.exp (-F x)) (volume : Measure E)) (hr : 0 < r) :
    let P := smoothedPotential (gibbs F) r
    ContDiff ℝ 2 P ∧ HessianBounds P (α/(1+α*r^2)) (β/(1+β*r^2)) := by
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
  have hβ := hα.le.trans hαβ
  exact ⟨smoothedPotential_contDiff _ hr,
    fun y v => ⟨smoothed_hessian_lower hF hα hαβ hH hI hr y v,
      smoothed_hessian_upper hF hβ (fderiv_lipschitz hF hα.le hβ hH)
        (fun x w => (hH x w).2) hI hr y v⟩⟩

/-- Positive Hessian alone supplies an integrable Gibbs weight. Work on
the line from zero, subtract the scalar quadratic, and apply the
first-order convex supporting-line inequality to the resulting function. -/
theorem integral_finite_of_hessian_lower {F : E → ℝ} {m : ℝ}
    (hF : ContDiff ℝ 2 F) (hm : 0 < m)
    (hH : ∀ x v, m*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ F) x v v) :
    Integrable (fun x => Real.exp (-F x)) (volume : Measure E) := by
  have hFd := hF.differentiable (by norm_num)
  have hFdd := (hF.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have hfirst (x : E) : F 0 + fderiv ℝ F 0 x + m/2*‖x‖^2 ≤ F x := by
    let c := m*‖x‖^2
    let f := fun t : ℝ => F (t • x) - c/2*t^2
    let d := fun t : ℝ => fderiv ℝ F (t • x) x - c*t
    let D := fun t : ℝ => fderiv ℝ (fderiv ℝ F) (t • x) x x - c
    have hline (t : ℝ) : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have hd (t : ℝ) : HasDerivAt f (d t) t := by
      have hquad : HasDerivAt (fun s : ℝ => c/2*s^2) (c*t) t := by
        convert ((hasDerivAt_id t).pow 2).const_mul (c/2) using 1
        · rfl
        · simp only [id_eq]; ring
      exact ((hFd _).hasFDerivAt.comp_hasDerivAt t (hline t)).sub hquad
    have hD (t : ℝ) : HasDerivAt d (D t) t := by
      have h := ((hFdd _).hasFDerivAt.comp_hasDerivAt t (hline t)).clm_apply
        (hasDerivAt_const t x)
      convert h.sub ((hasDerivAt_id t).const_mul c) using 1
      · rfl
      · simp [D, ContinuousLinearMap.map_zero]
    have hc := convexOn_of_hasDerivWithinAt2_nonneg (f := f) (f' := d) (f'' := D)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => (hD t).hasDerivWithinAt)
      (fun t _ => sub_nonneg.mpr (hH (t • x) x))
    have htan := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one (hd 0)
    rw [slope_def_field] at htan
    simp only [d, f, zero_smul, mul_zero, sub_zero, one_smul, one_pow, mul_one, div_one,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] at htan
    dsimp only [c] at htan
    linarith only [htan]
  let d := ‖fderiv ℝ F 0‖
  let b := F 0 - (m/2)⁻¹ / 2 * d^2
  have hbound (x : E) : b + m/4*‖x‖^2 ≤ F x := by
    have hD := ContinuousLinearMap.le_opNorm (fderiv ℝ F 0) x
    rw [Real.norm_eq_abs, abs_le] at hD
    have hY := two_mul_le_add_mul_sq (a := ‖x‖) (b := d) (show 0 < m/2 by positivity)
    dsimp only [b, d] at *
    linarith only [hfirst x, hD.1, hY]
  let a := m/4
  have hg : Integrable (fun x : E => Real.exp (-a*‖x‖^2)) volume := by
    have hh := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
      (b := (a : ℂ)) (w := (0 : E)) (c := 0) (by
        simpa only [Complex.ofReal_re] using (show 0 < a from by dsimp [a]; positivity))
    have he := hh.re
    rw [RCLike.re_eq_complex_re] at he
    apply he.congr
    filter_upwards with x
    simp only [zero_mul, add_zero]
    rw [show -(a : ℂ)* (‖x‖ : ℂ)^2 = ((-a*‖x‖^2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.exp_ofReal_re]
  refine (hg.const_mul (Real.exp (-b))).mono'
    (Real.continuous_exp.comp hF.continuous.neg).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by dsimp only [a]; linarith only [hbound x])

/-- The exact callback required by the v13 Gaussian mollifier argument:
the unnormalized convolution has Hessian in
`[α/(1+αη), β/(1+βη)]`, without any mode, partition or score premise. -/
theorem gaussPotential_bounds {F : E → ℝ} {α β C η : ℝ}
    (hF : ContDiff ℝ 2 F) (hα : 0 < α) (hαβ : α ≤ β) (hH : HessianBounds F α β)
    (hC : 0 < C) (hη : 0 < η) :
    let P := gaussPotential volume C η F
    ContDiff ℝ 2 P ∧ HessianBounds P (α/(1+α*η)) (β/(1+β*η)) := by
  have hi := integral_finite_of_hessian_lower hF hα (fun x v => (hH x v).1)
  let r := Real.sqrt η
  have hr : 0 < r := Real.sqrt_pos.mpr hη
  have hrη : r^2 = η := Real.sq_sqrt hη.le
  let c := Real.log (partition F) + Real.log C - Real.log (gaussPrefactor E η)
  let Q := smoothedPotential (gibbs F) r
  let P := gaussPotential volume C η F
  have he : Q = fun y => P y + c := by
    have hh := smoothedPotential_normalized_eq hF.continuous hi (a := 1) one_pos hr hC
    have hscaled : scaledPotential F 1 = F := by
      funext x
      simp only [scaledPotential, Real.sqrt_one, one_smul]
    simpa only [Q, P, c, hscaled, Real.sqrt_one, one_smul, one_mul, hrη] using hh
  have hf : fderiv ℝ Q = fderiv ℝ P := by
    rw [he]
    exact funext fun _ => fderiv_add_const _
  have hdiff : ContDiff ℝ 2 Q ∧ HessianBounds Q (α/(1+α*η)) (β/(1+β*η)) := by
    simpa only [hrη] using (smooth_gibbs_bounds hF hα hαβ hH hi hr)
  have hP : P = fun y => Q y - c := by
    funext y
    rw [he]
    exact (add_sub_cancel_right (P y) c).symm
  change ContDiff ℝ 2 P ∧ HessianBounds P (α/(1+α*η)) (β/(1+β*η))
  refine ⟨?_, ?_⟩
  · rw [hP]
    exact hdiff.1.sub contDiff_const
  · simpa only [HessianBounds, hf] using hdiff.2

/-- V13 §3 Eq. (hessian) for the normalized scaled posterior, now with its
smooth-prior premise discharged by the checked Gibbs variance theorem and
the elementary score-position variance inequality. -/
theorem v13_normalized_posterior_curvature {U : E → ℝ}
    {κ a r : ℝ} (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x0 : E) (hmode : ∀ x, U x0 ≤ U x) :
    let p := gibbs (scaledPotential U a)
    IsProbabilityMeasure p ∧ HessianBounds (smoothedPotential p r) (a/(κ+a)) a ∧
      (∀ y v w : E, fderiv ℝ (fderiv ℝ (smoothedPotential p r)) y v w =
        (r^2)⁻¹ * inner ℝ v w - (r^4)⁻¹ * covarianceBilin (posterior p r y) v w) := by
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hη : 0 < a*r^2 := by positivity
  apply normalized_posterior_curvature hk ha hr hr1 hsc hd hLip x0 hmode
  intro V hV hH
  have hh := gaussPotential_bounds hV (inv_pos.mpr hk') ((inv_le_one₀ hk').2 hk) hH
    (gaussPrefactor_pos (E := E) hη) hη
  have he : κ⁻¹ / (1+κ⁻¹*(a*r^2)) = 1/(κ+a*r^2) := by
    have hden : 0 < κ+a*r^2 := by positivity
    have hd' : 0 < 1+κ⁻¹*(a*r^2) := by positivity
    field_simp [hk'.ne', hden.ne', hd'.ne']
  rw [he] at hh
  simpa only [one_mul] using hh

end
end ColdStartV13.SmoothGibbsCurvature
