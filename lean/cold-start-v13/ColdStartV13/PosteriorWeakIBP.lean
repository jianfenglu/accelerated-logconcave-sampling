import ColdStartV13.GaussianGibbsIBP
import ColdStartV13.PosteriorMoments
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak integration by parts for the genuine posterior Hessian

A Lipschitz force is differentiable almost everywhere by Rademacher.
Its canonical Fréchet derivative is used without requiring existence
at every point. We first prove weak integration by parts against a
smooth compact test, then remove the cutoff with three dominated
convergence arguments.
-/

namespace ColdStartV13.PosteriorWeakIBP

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped NNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Weak integration by parts for a Lipschitz observable against a C¹
compactly supported test, with the genuine Fréchet derivative a.e. -/
theorem compact_ibp {g f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : E) :
    (∫ x, fderiv ℝ f x v * g x) = -(∫ x, f x * fderiv ℝ g x v) := by
  obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have h := hf.integral_lineDeriv_mul_eq (μ := (volume : Measure E)) hK hc v
  have h₁ : (fun x => lineDeriv ℝ f x v * g x) =ᵐ[(volume : Measure E)]
      (fun x => fderiv ℝ f x v * g x) := by
    filter_upwards [hf.ae_differentiableAt (μ := (volume : Measure E))] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  rw [integral_congr_ae h₁] at h
  have h₂ : (fun x => lineDeriv ℝ g x (-v) * f x) =
      fun x => -(f x * fderiv ℝ g x v) := by
    funext x
    rw [(hg.differentiable_one x).lineDeriv_eq_fderiv, map_neg]
    ring
  rw [h₂, integral_neg] at h
  exact h

private theorem integral_mul_tendsto_of_bound {f : E → ℝ} (hf : Integrable f (volume : Measure E))
    {g : ℕ → E → ℝ} {h : E → ℝ} {C : ℝ}
    (hg : ∀ n, Continuous (g n)) (hw : ∀ n x, ‖g n x‖ ≤ C)
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (h x))) :
    Tendsto (fun n => ∫ x, f x * g n x) atTop (𝓝 (∫ x, f x * h x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * C)
  · intro n
    exact hf.aestronglyMeasurable.mul (hg n).aestronglyMeasurable
  · exact hf.norm.mul_const C
  · intro n
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hw n x) (norm_nonneg _)
  · exact Eventually.of_forall fun x => tendsto_const_nhds.mul (ht x)

/-- Noncompact weak integration by parts. Each expression needed to
remove the cutoff is required to be integrable; this does not presume
that the Lipschitz observable is twice differentiable anywhere. -/
theorem weak_ibp {g f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (v : E)
    (hg : ContDiff ℝ 1 g)
    (hfg : Integrable (fun x => f x * g x) volume)
    (hg'f : Integrable (fun x => f x * fderiv ℝ g x v) volume)
    (hgf' : Integrable (fun x => fderiv ℝ f x v * g x) volume) :
    (∫ x, fderiv ℝ f x v * g x) = -(∫ x, f x * fderiv ℝ g x v) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let s := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hs₁ (n : ℕ) : s n ≤ 1 := by
    dsimp only [s]
    exact (div_le_iff₀ (by positivity)).2 (by simp)
  have hs₀ : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let χ := fun n : ℕ => fun x : E => b (s n • x)
  have hχ (n : ℕ) : ContDiff ℝ 1 (χ n) := b.contDiff.comp (contDiff_const.smul contDiff_id)
  have hχc (n : ℕ) : HasCompactSupport (χ n) := b.hasCompactSupport.comp_smul (hs n).ne'
  obtain ⟨C, hC⟩ := (b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport one_ne_zero
  let k : ℕ → ℝ≥0 := fun n => ⟨s n, (hs n).le⟩
  have hχLip (n : ℕ) : LipschitzWith (C * k n) (χ n) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul]
    have hh := hC.norm_sub_le (s n • x) (s n • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hs n).le] at hh
    change ‖b (s n • x) - b (s n • y)‖ ≤ ((C : ℝ)*s n)*‖x-y‖
    simpa only [mul_assoc] using hh
  have hχle (n : ℕ) (x : E) : ‖χ n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (b.nonneg' _)]
    exact b.le_one
  have hχderiv (n : ℕ) (x : E) :
      ‖fderiv ℝ (χ n) x v‖ ≤ ((C : ℝ)*s n)*‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hχLip n)) (norm_nonneg _))
  have hχt (x : E) : Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    have hh := b.continuous.continuousAt.tendsto.comp (hs₀.smul (tendsto_const_nhds (x:=x)))
    have hb0 : b (0 : E) = 1 := b.one_of_mem_closedBall (by simp [b])
    simpa [Function.comp_def, χ, hb0] using hh
  have hχdt (x : E) : Tendsto (fun n => fderiv ℝ (χ n) x v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hχderiv n x)
    simpa using (hs₀.const_mul (C : ℝ)).mul_const ‖v‖
  let A := fun n => ∫ x, (fderiv ℝ f x v * g x) * χ n x
  let B := fun n => ∫ x, (f x * fderiv ℝ g x v) * χ n x
  let D := fun n => ∫ x, (f x * g x) * fderiv ℝ (χ n) x v
  have hAt : Tendsto A atTop (𝓝 (∫ x, fderiv ℝ f x v * g x)) := by
    simpa only [A, mul_one] using
      integral_mul_tendsto_of_bound hgf' (fun n => (hχ n).continuous) hχle hχt
  have hBt : Tendsto B atTop (𝓝 (∫ x, f x * fderiv ℝ g x v)) := by
    simpa only [B, mul_one] using
      integral_mul_tendsto_of_bound hg'f (fun n => (hχ n).continuous) hχle hχt
  have hχdCont (n : ℕ) : Continuous (fun x => fderiv ℝ (χ n) x v) :=
    (hχ n).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
  have hχdle (n : ℕ) (x : E) : ‖fderiv ℝ (χ n) x v‖ ≤ (C : ℝ)*‖v‖ :=
    (hχderiv n x).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right C.coe_nonneg (hs₁ n)) (norm_nonneg _))
  have hDt : Tendsto D atTop (𝓝 0) := by
    simpa only [D, mul_zero, integral_zero] using
      integral_mul_tendsto_of_bound hfg
        hχdCont hχdle hχdt
  have he (n : ℕ) : A n = -(B n + D n) := by
    have hh := compact_ibp hf (hg.mul (hχ n)) (hχc n).mul_left v
    have hh₁ : (fun x => fderiv ℝ f x v * (g x * χ n x)) =
        fun x => (fderiv ℝ f x v * g x) * χ n x := funext (fun x => by ring)
    have hh₂ : (fun x => f x * fderiv ℝ (fun z => g z * χ n z) x v) =
        fun x => (f x * fderiv ℝ g x v) * χ n x + (f x * g x) * fderiv ℝ (χ n) x v := by
      funext x
      rw [fderiv_fun_mul (hg.differentiable_one x) ((hχ n).differentiable_one x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hh₁, hh₂] at hh
    have hI₁ : Integrable (fun x => (f x * fderiv ℝ g x v) * χ n x)
        (volume : Measure E) := by
      refine hg'f.norm.mono' (hg'f.aestronglyMeasurable.mul
        (hχ n).continuous.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      change ‖(f x * fderiv ℝ g x v) * χ n x‖ ≤ ‖f x * fderiv ℝ g x v‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg (f x * fderiv ℝ g x v)) (hχle n x)
    have hI₂ : Integrable (fun x => (f x * g x) * fderiv ℝ (χ n) x v)
        (volume : Measure E) := by
      refine (hfg.norm.mul_const ((C : ℝ)*‖v‖)).mono'
        (hfg.aestronglyMeasurable.mul (hχdCont n).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      change ‖(f x * g x) * fderiv ℝ (χ n) x v‖ ≤ ‖f x * g x‖ * ((C : ℝ)*‖v‖)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hχdle n x) (norm_nonneg _)
    rw [integral_add hI₁ hI₂] at hh
    exact hh
  have hR := (hBt.add hDt).neg
  rw [add_zero] at hR
  refine tendsto_nhds_unique hAt ?_
  exact hR.congr' (Eventually.of_forall (fun n => (he n).symm))


open GaussianGibbsIBP GaussianConvolution

/-- The actual normalized Gibbs score test against a Lipschitz
observable. Only first-order smoothness of the potential is needed. -/
theorem tilted_covariance_score_weak (W f : E → ℝ) (v : E) (hW : ContDiff ℝ 1 W)
    {L : ℝ≥0} (hLip : LipschitzWith L f)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hscore : MemLp (fun x => fderiv ℝ W x v) 2 (gibbs W))
    (hf : MemLp f 2 (gibbs W))
    (hdf : Integrable (fun x => fderiv ℝ f x v) (gibbs W)) :
    covariance f (fun x => fderiv ℝ W x v) (gibbs W) =
      ∫ x, fderiv ℝ f x v ∂(gibbs W) := by
  let e : E → ℝ := fun x => Real.exp (-W x)
  have hq : IsProbabilityMeasure (gibbs W) := isProbabilityMeasure_tilted hZ
  have he : ContDiff ℝ 1 e := hW.neg.exp
  have hD (x : E) : HasFDerivAt e (-(e x) • fderiv ℝ W x) x := by
    simpa only [e, Pi.neg_apply, smul_neg, neg_smul] using
      ((hW.differentiable_one x).hasFDerivAt.neg.exp)
  have hd : (fun x => f x * fderiv ℝ e x v) =
      (fun x => -(e x * (f x * fderiv ℝ W x v))) := by
    funext x
    rw [(hD x).fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  have h₁ : Integrable (fun x => f x * e x) (volume : Measure E) := by
    simpa only [e, smul_eq_mul, mul_comm] using (integrable_tilted_iff hZ _).mp (hf.integrable (by norm_num))
  have h₂ : Integrable (fun x => f x * fderiv ℝ e x v) (volume : Measure E) := by
    rw [hd]
    exact ((integrable_tilted_iff hZ _).mp (hf.integrable_mul hscore)).neg
  have h₃ : Integrable (fun x => fderiv ℝ f x v * e x) (volume : Measure E) := by
    simpa only [e, smul_eq_mul, mul_comm] using (integrable_tilted_iff hZ _).mp hdf
  have hibp := weak_ibp hLip v he h₁ h₂ h₃
  rw [hd, integral_neg, neg_neg] at hibp
  have hzero : (∫ x, fderiv ℝ W x v ∂(gibbs W)) = 0 := by
    symm
    simpa using integral_fderiv_eq_integral_score_mul W (fun _ => 1) v hW.differentiable_one
      (differentiable_const 1) hZ hscore (memLp_const 1) (by simp)
  have hnorm (g : E → ℝ) :
      (∫ x, g x ∂(gibbs W)) = (∫ x, e x * g x) / (∫ x, e x) := by
    rw [gibbs, integral_tilted, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change e x / (∫ z, e z) * g x = e x * g x / (∫ z, e z)
    ring
  rw [covariance_eq_sub hf hscore, hzero, mul_zero, sub_zero, hnorm, hnorm]
  simp only [Pi.mul_apply]
  rw [← hibp]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => mul_comm _ _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem lipschitz_coordinate_memLp {p : Measure E} [IsFiniteMeasure p]
    {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (hp : MemLp (id : E → E) 2 p) :
    MemLp f 2 p := by
  let g := fun x => f x - f 0
  have hg : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [g, dist_eq_norm, sub_sub_sub_cancel_right] using hf.dist_le_mul x y
  have hm := hg.comp_memLp (by simp [g]) hp
  have hc : MemLp (fun _ : E => f 0) 2 p := memLp_const _
  exact (memLp_congr_ae (Eventually.of_forall (fun x => by simp [g, Pi.add_apply]))).mp
    (hm.add hc)

/-- The second Hessian representation for a genuine C¹,¹ prior. The
prior's canonical Fréchet Hessian is defined a.e. by Rademacher and
integrated against the actual Gaussian posterior. All posterior
moments are derived from the finite partition and the Lipschitz force. -/
theorem genuine_posterior_second_hessian {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hLip : LipschitzWith L (fderiv ℝ F))
    (hZ : Integrable (fun x => Real.exp (-F x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (y v w : E) :
    let μ := gibbs F
    let q := posterior μ r y
    (∀ᵐ x ∂q, DifferentiableAt ℝ (fderiv ℝ F) x) ∧
    fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) y v w =
      (∫ x, fderiv ℝ (fderiv ℝ F) x v w ∂q) -
      covariance (fun x => fderiv ℝ F x v) (fun x => fderiv ℝ F x w) q := by
  intro μ q
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let a : ℝ := (r^2)⁻¹
  let W : E → ℝ := fun x => F x + a/2 * ‖x-y‖^2
  have he : q = gibbs W := posterior_eq_gibbs_precision F hZ r y
  have hWc : ContDiff ℝ 1 W := hF.add
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)))
  have hWZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure E) := by
    refine hZ.mono' hWc.continuous.neg.rexp.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    have hx : 0 ≤ a/2 * ‖x-y‖^2 := by dsimp [a]; positivity
    dsimp only [W]
    linarith only [hx]
  have hq : IsProbabilityMeasure (gibbs W) := isProbabilityMeasure_tilted hWZ
  have hp : MemLp (id : E → E) 2 (gibbs W) := he ▸ (PosteriorMoments.position_memLp μ hr y).2
  have hAE : ∀ᵐ x ∂(gibbs W), DifferentiableAt ℝ (fderiv ℝ F) x :=
    (tilted_absolutelyContinuous volume (fun x => -W x)).ae_le
      (hLip.ae_differentiableAt (μ := (volume : Measure E)))
  refine ⟨he.symm ▸ hAE, ?_⟩
  let T (u : E) : E → ℝ := fun x => inner ℝ u (x-y)
  let B (u : E) : E → ℝ := fun x => fderiv ℝ F x u
  have hT (u : E) : MemLp (T u) 2 (gibbs W) := (hp.sub (memLp_const y)).const_inner u
  have hBLip (u : E) :
      LipschitzWith (‖ContinuousLinearMap.apply ℝ ℝ u‖₊ * L) (B u) :=
    (ContinuousLinearMap.apply ℝ ℝ u).lipschitzWith.comp hLip
  have hB (u : E) : MemLp (B u) 2 (gibbs W) := lipschitz_coordinate_memLp (hBLip u) hp
  have hTd (u x : E) : HasFDerivAt (T u) (innerSL ℝ u) x := by
    simpa only [T, Function.comp_def, id_eq, innerSL_apply_apply, ContinuousLinearMap.comp_id] using
      (innerSL ℝ u).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  have hBd (u : E) : ∀ᵐ x ∂(gibbs W), HasFDerivAt (B u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ F) x)) x := by
    filter_upwards [hAE] with x hx
    exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hx.hasFDerivAt
  have hWd (x : E) : HasFDerivAt W
      (fderiv ℝ F x + a • innerSL ℝ (x-y)) x := by
    convert (hF.differentiable_one x).hasFDerivAt.add
      (((hasFDerivAt_id x).sub_const y).norm_sq.const_mul (a/2)) using 1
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
  have hW (u : E) : MemLp (fun x => fderiv ℝ W x u) 2 (gibbs W) := by
    rw [hWcoord]
    exact (hB u).add ((hT u).const_smul a)
  have hTc : (fun x => fderiv ℝ (T v) x w) = (fun _ : E => inner ℝ v w) := by
    funext x
    rw [(hTd v x).fderiv, innerSL_apply_apply]
  have hBc : (fun x => fderiv ℝ (B w) x v) =ᵐ[gibbs W]
      (fun x => fderiv ℝ (fderiv ℝ F) x v w) := by
    filter_upwards [hBd w] with x hx
    rw [hx.fderiv]
    rfl
  have hBI : Integrable (fun x => fderiv ℝ (B w) x v) (gibbs W) := by
    refine (integrable_const (μ := gibbs W) ((‖ContinuousLinearMap.apply ℝ ℝ w‖₊ * L : ℝ≥0)
      * ‖v‖ : ℝ)).mono' ((measurable_fderiv_apply_const ℝ (B w) v).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hBLip w)) (norm_nonneg _))
  have hlin := tilted_covariance_score W (T v) w hWc.differentiable_one
    (fun x => (hTd v x).differentiableAt) hWZ (hW w) (hT v) (by rw [hTc]; exact integrable_const _)
  have hscore := tilted_covariance_score_weak W (B w) v hWc (hBLip w) hWZ (hW v) (hB w) hBI
  rw [hWcoord, hTc, integral_const, probReal_univ, one_smul] at hlin
  rw [hWcoord, integral_congr_ae hBc] at hscore
  have hcov : covariance (T v) (T w) (gibbs W) = covarianceBilin (gibbs W) v w := by
    have hpv (u : E) : Integrable (fun x => inner ℝ u x) (gibbs W) :=
      (hp.const_inner u).integrable (by norm_num)
    rw [covarianceBilin_apply_eq_cov hp]
    simp only [T, inner_sub_right, covariance_sub_const_left (hpv v),
      covariance_sub_const_right (hpv w)]
  have hsecond := second_hessian_of_covariance_identities (hT v) (hT w) (hB v) (hB w) _ _ _
    hlin hscore
  rw [hcov] at hsecond
  change fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) y v w =
    (∫ x, fderiv ℝ (fderiv ℝ F) x v w ∂q) - covariance (B v) (B w) q
  rw [posterior_hessian_eq μ hr, show posterior μ r y = q from rfl, he]
  simpa only [a, inv_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using hsecond


/-- V13 §3, second Hessian identity for the regularity actually assumed
by the main theorem, without a smooth-prior assumption or any Hessian
of the prior defined by hand on an exceptional set. -/
theorem v13_genuine_posterior_second_hessian {U : E → ℝ} {κ a r : ℝ}
    (hκ : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (y v w : E) :
    let F := GibbsCurvature.scaledPotential U a
    let μ := gibbs F
    let q := posterior μ r y
    (∀ᵐ x ∂q, DifferentiableAt ℝ (fderiv ℝ F) x) ∧
    fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) y v w =
      (∫ x, fderiv ℝ (fderiv ℝ F) x v w ∂q) -
      covariance (fun x => fderiv ℝ F x v) (fun x => fderiv ℝ F x w) q := by
  intro F
  let s := Real.sqrt a
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = a := Real.sq_sqrt ha.le
  have hsc₀ : 0 < κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hκ)
  have hZU := GibbsCurvature.gibbs_integrable_of_mode hsc₀ hsc hd.continuous x₀ hmode
  have hZF := GibbsCurvature.scaled_integrable ha hZU
  have hDF (x : E) : fderiv ℝ F x = s • fderiv ℝ U (s • x) := by
    have h := (hd (s • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s)
    convert h.fderiv using 1
    · rfl
    · ext z
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  let aNN : ℝ≥0 := ⟨a, ha.le⟩
  have hFL : LipschitzWith aNN (fderiv ℝ F) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, hDF x, hDF y, ← smul_sub, norm_smul, Real.norm_of_nonneg hs]
    have hh := hLip (s • x) (s • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs] at hh
    refine (mul_le_mul_of_nonneg_left hh hs).trans_eq ?_
    change s * (s * ‖x-y‖) = a * ‖x-y‖
    rw [← hs₂]
    ring
  have hFD : Differentiable ℝ F := hd.comp ((contDiff_const.smul contDiff_id).differentiable_one)
  have hCF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hFD, hFL.continuous⟩
  exact genuine_posterior_second_hessian hCF hFL hZF hr y v w

end
end ColdStartV13.PosteriorWeakIBP
