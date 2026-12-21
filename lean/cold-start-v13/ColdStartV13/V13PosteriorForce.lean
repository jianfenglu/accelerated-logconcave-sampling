import ColdStartV13.PosteriorCovarianceLimit
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Transfer of an anisotropic force-variance bound to C¹,¹ potentials

The only unproved analytic premise of this module is the anisotropic
force estimate for a C² potential. Compact convolution retains the
two Hessian bounds, and the true normalized posterior force variance
and observation Hessian converge along the same mollification.
-/

namespace ColdStartV13.V13PosteriorForce

open MeasureTheory ProbabilityTheory Filter
open CurvatureBridge GibbsCurvature GaussianConvolution PosteriorCovarianceLimit
open scoped NNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A diagonal entry of `Cov(∇F(A))` under the actual Gaussian posterior. -/
def forceVariance (F : E → ℝ) (r : ℝ) (y v : E) : ℝ :=
  covariance (fun x => fderiv ℝ F x v) (fun x => fderiv ℝ F x v)
    (posterior (gibbs F) r y)

/-- The scalar observable really is the corresponding projection of
the vector force, by the real gradient–Fréchet derivative identity. -/
theorem forceVariance_eq_gradient_covariance (F : E → ℝ) (r : ℝ) (y v : E) :
    forceVariance F r y v =
      covariance (fun x => inner ℝ (gradient F x) v) (fun x => inner ℝ (gradient F x) v)
        (posterior (gibbs F) r y) := by
  simp only [forceVariance, inner_gradient_left]

/-- A diagonal entry of the Hessian of the Gaussian-smoothed potential. -/
def observationHessian (F : E → ℝ) (r : ℝ) (y v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs F) r)) y v v

/-- Smooth force estimate isolated for an anisotropic Brascamp–Lieb
consumer (or an equivalent direct force-variance argument). -/
def SmoothForceEstimate (m β r : ℝ) : Prop :=
  ∀ V : E → ℝ, ContDiff ℝ 2 V → HessianBounds V m β →
    Integrable (fun x => Real.exp (-V x)) volume →
    ∀ y v : E, forceVariance V r y v ≤ (β*r^2) * observationHessian V r y v

/-- The positive Hessian lower and upper bounds are preserved by smooth
mollification; both sides of the smooth force inequality pass to the
limit, with the same fixed observation and no weakened constant. -/
theorem force_bound_of_smooth {F : E → ℝ} {m : ℝ} {β : ℝ≥0} {r : ℝ}
    (hm : 0 < m) (hsc : StrongConvexOn Set.univ m F)
    (hF : ContDiff ℝ 1 F) (hLip : LipschitzWith β (fderiv ℝ F))
    (x₀ : E) (hmode : ∀ x, F x₀ ≤ F x) (hr : 0 < r)
    (hsmooth : SmoothForceEstimate (E := E) m β r) (y v : E) :
    forceVariance F r y v ≤ ((β : ℝ)*r^2) * observationHessian F r y v := by
  let s := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  let b := fun n : ℕ => (⟨s n / 2, s n, half_pos (hs n), half_lt_self (hs n)⟩ :
    ContDiffBump (0 : E))
  let V := fun n => mollify volume ((b n).normed volume) F
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := tendsto_bump_posterior_covariance hF hLip hm hsc x₀ hmode hr y v v b hb
  have hH := tendsto_bump_posterior_hessian hF hLip hm hsc x₀ hmode hr y v v b hb
  have hB := bounds_of_strongConvex_lipschitz hsc (hF.differentiable_one) hLip.norm_sub_le
  have hmoll n := hB.bump volume hF.continuous hm.le β.coe_nonneg (b n)
  have hZ := gibbs_integrable_of_mode hm hsc hF.continuous x₀ hmode
  have hZV (n : ℕ) : Integrable (fun x => Real.exp (-V n x)) (volume : Measure E) := by
    refine hZ.mono' ((hmoll n).1.continuous.neg.rexp.aestronglyMeasurable)
      (Eventually.of_forall (fun x => ?_))
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp, neg_le_neg_iff]
    exact ((hmoll n).2.2 x).1
  change Tendsto (fun n => forceVariance (V n) r y v) atTop (𝓝 (forceVariance F r y v)) at hc
  change Tendsto (fun n => observationHessian (V n) r y v) atTop
    (𝓝 (observationHessian F r y v)) at hH
  exact le_of_tendsto_of_tendsto' hc (hH.const_mul _) fun n =>
    hsmooth (V n) (hmoll n).1 (hmoll n).2.1 (hZV n) y v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem scaled_strongConvexOn {U : E → ℝ} {m a : ℝ} (ha : 0 ≤ a)
    (hsc : StrongConvexOn Set.univ m U) :
    StrongConvexOn Set.univ (a*m) (scaledPotential U a) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ t q ht hq htq
  let c := Real.sqrt a
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : c^2 = a := Real.sq_sqrt ha
  have h := hsc.2 (Set.mem_univ (c • x)) (Set.mem_univ (c • y)) ht hq htq
  change U (t • (c • x) + q • (c • y)) ≤ t * U (c • x) + q * U (c • y) -
    t*q*(m/2 * ‖c • x-c • y‖^2) at h
  change U (c • (t • x + q • y)) ≤ t * U (c • x) + q * U (c • y) -
    t*q*(a*m/2 * ‖x-y‖^2)
  rw [smul_add, smul_comm c t, smul_comm c q]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc, mul_pow, hc₂] at h
  convert h using 1; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem scaled_fderiv {U : E → ℝ} (hD : Differentiable ℝ U) (a : ℝ) (x : E) :
    fderiv ℝ (scaledPotential U a) x = Real.sqrt a • fderiv ℝ U (Real.sqrt a • x) := by
  have h := (hD (Real.sqrt a • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (Real.sqrt a))
  convert h.fderiv using 1
  · rfl
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem scaled_fderiv_lipschitz_one {U : E → ℝ} (hD : Differentiable ℝ U)
    (a : ℝ≥0) (hL : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖) :
    LipschitzWith a (fderiv ℝ (scaledPotential U a)) := by
  let s := Real.sqrt (a:ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = (a:ℝ) := Real.sq_sqrt a.coe_nonneg
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, scaled_fderiv hD a x, scaled_fderiv hD a y,
    ← smul_sub, norm_smul, dist_eq_norm]
  have hh := hL (s • x) (s • y)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs] at hh
  rw [Real.norm_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_left hh hs).trans_eq ?_
  rw [← hs₂]
  ring

/-- The exact C¹,¹ force-variance bound for the actual scaled prior of
v13, conditional only on the smooth force estimate. -/
theorem v13_force_bound_of_smooth {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x)
    (hsmooth : SmoothForceEstimate (E := E) (a/κ) a r) (y v : E) :
    let F := scaledPotential U a
    forceVariance F r y v ≤ (a*r^2) * observationHessian F r y v := by
  intro F
  let c := Real.sqrt a
  let m := a/κ
  have hm : 0 < m := div_pos ha (zero_lt_one.trans_le hk)
  have hc : 0 < c := Real.sqrt_pos.mpr ha
  have hFL : LipschitzWith (⟨a,ha.le⟩ : ℝ≥0) (fderiv ℝ F) :=
    scaled_fderiv_lipschitz_one hd ⟨a,ha.le⟩ hLip
  have hFD : Differentiable ℝ F := hd.comp ((contDiff_const.smul contDiff_id).differentiable_one)
  have hCF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hFD, hFL.continuous⟩
  have hSF : StrongConvexOn Set.univ m F := by
    simpa only [m, div_eq_mul_inv] using scaled_strongConvexOn ha.le hsc
  have hFM (x : E) : F (c⁻¹ • x₀) ≤ F x := by
    change U (c • (c⁻¹ • x₀)) ≤ U (c • x)
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    exact hmode _
  exact force_bound_of_smooth hm hSF hCF hFL (c⁻¹ • x₀) hFM hr hsmooth y v

end
end ColdStartV13.V13PosteriorForce
