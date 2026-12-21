import ColdStartV13.CurvatureBridge
import ColdStartV13.GaussianConvolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

/-!
# Gibbs normalization and Gaussian curvature

V13 uses a normalized prior, whereas the C²-prior comparison theorem takes
an unnormalized potential. This module identifies the exact additive shift
between those two conventions and obtains the positive finite prior partition
from the given strong-convexity modulus and mode. It composes the mollification
bridge with the Gaussian regularity and covariance identities. The C²-prior
curvature comparison itself is an explicit premise.
-/

namespace ColdStartV13.GibbsCurvature

open MeasureTheory ProbabilityTheory CurvatureBridge GaussianConvolution
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual prior potential scaling and Gibbs normalization in v13. -/
def scaledPotential (U : E → ℝ) (a : ℝ) : E → ℝ := fun x => U (Real.sqrt a • x)

def gibbs (U : E → ℝ) : Measure E := (volume : Measure E).tilted (fun x => -U x)

def partition (U : E → ℝ) : ℝ := ∫ x, Real.exp (-U x) ∂(volume : Measure E)

def gaussPrefactor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (η : ℝ) : ℝ :=
  ((Real.sqrt (2 * Real.pi * η))⁻¹)^Module.finrank ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussPrefactor_pos {η : ℝ} (hη : 0 < η) : 0 < gaussPrefactor E η := by
  unfold gaussPrefactor
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A mode plus strong convexity gives a quadratic domination using a
single midpoint inequality. The factor 1/4 rather than 1/2 is enough
for integrability, and no differentiability is needed in this step. -/
theorem mode_quadratic {U : E → ℝ} {m : ℝ} (hm : StrongConvexOn Set.univ m U)
    (x0 : E) (hmode : ∀ x, U x0 ≤ U x) (x : E) :
    U x0 + m/4 * ‖x-x0‖^2 ≤ U x := by
  have hmid := hm.2 (Set.mem_univ x) (Set.mem_univ x0)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hlo := hmode ((1/2 : ℝ) • x + (1/2 : ℝ) • x0)
  change U ((1/2 : ℝ) • x + (1/2 : ℝ) • x0) ≤
    (1/2) * U x + (1/2) * U x0 - (1/2) * (1/2) * (m/2 * ‖x-x0‖^2) at hmid
  linarith

private theorem integrable_gauss {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E => Real.exp (-a * ‖x‖^2)) volume := by
  have hcx : Integrable
      (fun x : E => Complex.exp (-(a : ℂ) * (‖x‖ : ℂ)^2 + 0 * (⟪(0 : E), x⟫ : ℂ))) volume := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
      (b := (a : ℂ)) (w := (0 : E)) (c := 0) (by simpa using ha)
  have hre := hcx.re
  rw [RCLike.re_eq_complex_re] at hre
  refine hre.congr ?_
  filter_upwards with x
  simp only [zero_mul, add_zero]
  rw [show -(a : ℂ) * (‖x‖ : ℂ)^2 = ((-a * ‖x‖^2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.exp_ofReal_re]

theorem gibbs_integrable_of_mode {U : E → ℝ} {m : ℝ} (hm : 0 < m)
    (h : StrongConvexOn Set.univ m U) (hc : Continuous U)
    (x0 : E) (hmode : ∀ x, U x0 ≤ U x) :
    Integrable (fun x => Real.exp (-U x)) (volume : Measure E) := by
  have hbase := (integrable_gauss (E:=E) (a:=m/4) (by positivity)).comp_sub_right x0
  have hdom := hbase.const_mul (Real.exp (-U x0))
  refine hdom.mono' hc.neg.rexp.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [mode_quadratic h x0 hmode x])

theorem partition_pos {U : E → ℝ} (hc : Continuous U)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) :
    0 < partition U :=
  integral_pos_of_integrable_nonneg_nonzero (x := (0 : E)) hc.neg.rexp hi
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'

theorem gibbs_probability {U : E → ℝ}
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) :
    IsProbabilityMeasure (gibbs U) := isProbabilityMeasure_tilted hi

theorem scaled_integrable {U : E → ℝ} {a : ℝ} (ha : 0 < a)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) :
    Integrable (fun x => Real.exp (-scaledPotential U a x)) (volume : Measure E) :=
  hi.comp_smul (Real.sqrt_pos.2 ha).ne'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem kernel_match {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y x : E) :
    ‖Real.sqrt a • y - Real.sqrt a • x‖^2 / (2*(a*r^2)) = ‖y-x‖^2 / (2*r^2) := by
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ha.le]
  field_simp [ha.ne', hr.ne']

theorem scaled_kernel_integral (U : E → ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : E) :
    ∫ x, Real.exp (-scaledPotential U a x - ‖y-x‖^2/(2*r^2)) ∂(volume : Measure E) =
      ((Real.sqrt a)^Module.finrank ℝ E)⁻¹ *
        ∫ x, Real.exp (-U x - ‖Real.sqrt a • y-x‖^2/(2*(a*r^2))) ∂(volume : Measure E) := by
  let f := fun x => Real.exp (-U x - ‖Real.sqrt a • y-x‖^2/(2*(a*r^2)))
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure E) f (Real.sqrt a)
    (hR := Real.sqrt_nonneg _)
  conv_rhs => rw [← smul_eq_mul, ← he]
  congr 1
  funext x
  dsimp only [f, scaledPotential]
  rw [kernel_match ha hr]

theorem scaled_partition (U : E → ℝ) {a : ℝ} (ha : 0 < a) :
    partition (scaledPotential U a) = ((Real.sqrt a)^Module.finrank ℝ E)⁻¹ * partition U := by
  simpa only [partition, scaledPotential, smul_eq_mul] using
    Measure.integral_comp_smul_of_nonneg (volume : Measure E) (fun x => Real.exp (-U x))
      (Real.sqrt a) (hR := (Real.sqrt_pos.2 ha).le)

private theorem kernel_integral_pos {U : E → ℝ} (hc : Continuous U)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {η : ℝ} (hη : 0 < η) (y : E) :
    0 < ∫ x, Real.exp (-U x - ‖y-x‖^2/(2*η)) ∂(volume : Measure E) := by
  have hk : Continuous (fun x => Real.exp (-U x - ‖y-x‖^2/(2*η))) :=
    (hc.neg.sub (((continuous_const.sub continuous_id').norm.pow 2).div_const _)).rexp
  refine integral_pos_of_integrable_nonneg_nonzero (x:=y) hk
    (hi.mono' hk.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_)))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

/-- Equality of the two actual potentials including their exact additive
normalization shift, for any choice of positive C in the unnormalized form. -/
theorem smoothedPotential_normalized_eq {U : E → ℝ} (hc : Continuous U)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {a r C : ℝ} (ha : 0 < a) (hr : 0 < r) (hC : 0 < C) :
    smoothedPotential (gibbs (scaledPotential U a)) r =
      fun y => gaussPotential volume C (a*r^2) U (Real.sqrt a • y) +
        (Real.log (partition U) + Real.log C - Real.log (gaussPrefactor E (r^2))) := by
  funext y
  have hZ := partition_pos hc hi
  have hp := kernel_integral_pos hc hi (show 0 < a*r^2 by positivity) (Real.sqrt a • y)
  let b := ∫ x, Real.exp (-U x - ‖Real.sqrt a • y - x‖^2 / (2*(a*r^2))) ∂(volume : Measure E)
  have hb : 0 < b := hp
  let z := ((Real.sqrt a)^Module.finrank ℝ E)⁻¹
  have hz : 0 < z := by unfold z; positivity
  let D := gaussPrefactor E (r^2)
  have hD : 0 < D := gaussPrefactor_pos (sq_pos_of_pos hr)
  have he : ∫ x, Real.exp (-‖y-x‖^2/(2*r^2)) ∂(gibbs (scaledPotential U a)) =
      b / partition U := by
    unfold gibbs
    rw [integral_exp_tilted]
    simp only [Pi.add_apply, neg_div, ← sub_eq_add_neg]
    change (∫ x, Real.exp (-scaledPotential U a x - ‖y-x‖^2/(2*r^2))) /
      partition (scaledPotential U a) = _
    rw [scaled_kernel_integral U ha hr y, scaled_partition U ha]
    change (z*b)/(z*partition U) = _
    field_simp [hz.ne', hZ.ne']
  change -Real.log (D * (∫ x, Real.exp (-‖y-x‖^2/(2*r^2)) ∂(gibbs (scaledPotential U a)))) =
    -Real.log (C*b) + (Real.log (partition U) + Real.log C - Real.log D)
  rw [he, Real.log_mul hD.ne' (div_pos hb hZ).ne', Real.log_div hb.ne' hZ.ne',
    Real.log_mul hC.ne' hb.ne']
  ring

/-- The covariance identity and both uniform curvature constants hold for
the actual normalized, scaled potential, assuming only the C²-prior core
curvature theorem at variance a*r². No extra smoothness or integration
premises are placed on the original prior. -/
theorem normalized_posterior_curvature {U : E → ℝ}
    {κ a r : ℝ} (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x0 : E) (hmode : ∀ x, U x0 ≤ U x)
    (hsmooth : ∀ V : E → ℝ, ContDiff ℝ 2 V → HessianBounds V κ⁻¹ 1 →
      let P := gaussPotential volume (gaussPrefactor E (a*r^2)) (a*r^2) V
      ContDiff ℝ 2 P ∧ HessianBounds P (1/(κ+a*r^2)) (1/(1+a*r^2))) :
    let p := gibbs (scaledPotential U a)
    IsProbabilityMeasure p ∧ HessianBounds (smoothedPotential p r) (a/(κ+a)) a ∧
      (∀ y v w : E, fderiv ℝ (fderiv ℝ (smoothedPotential p r)) y v w =
        (r^2)⁻¹ * inner ℝ v w - (r^4)⁻¹ * covarianceBilin (posterior p r y) v w) := by
  let p := gibbs (scaledPotential U a)
  have hk' : 0 < κ := lt_of_lt_of_le zero_lt_one hk
  have hi := gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hd.continuous x0 hmode
  have hp : IsProbabilityMeasure p := gibbs_probability (scaled_integrable ha hi)
  have hc := smoothedPotential_contDiff p hr
  have heq := smoothedPotential_normalized_eq hd.continuous hi ha hr
    (gaussPrefactor_pos (E:=E) (show 0 < a*r^2 by positivity))
  refine ⟨hp, ?_, posterior_hessian_eq p hr⟩
  rw [heq]
  apply v13_posterior_curvature volume hk ha hr hr1
    (gaussPrefactor_pos (show 0 < a*r^2 by positivity)) _ hsc hd hLip hi hsmooth
  exact heq ▸ hc

end
end ColdStartV13.GibbsCurvature
