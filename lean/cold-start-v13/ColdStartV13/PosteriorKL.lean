import ColdStartV13.GaussianConvolution
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Module

/-!
# KL between Gaussian posterior fibers

V13 §3, Eq. (posterior-lipschitz), upper inequality only.  Write the
posterior as a tilt in the linear parameter y/r². Its log normalizer
is the quadratic in y minus the negative logarithm of Gaussian
smoothing, up to a constant.  The KL is the corresponding Bregman
divergence. No differentiability of the prior is used.

The likelihood-ratio bridge uses Mathlib's llr_tilted_left and
llr_tilted_right, as in Samplinglib's TiltedLogRatio and TiltedKL.
-/

namespace ColdStartV13.PosteriorKL

open MeasureTheory ProbabilityTheory InformationTheory
open GaussianConvolution ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def exponent (r : ℝ) (y z : E) : ℝ := -‖z-y‖^2 / (2*r^2)

def partition (μ : Measure E) (r : ℝ) (y : E) : ℝ :=
  ∫ z, Real.exp (exponent r y z) ∂μ

def quadratic (r : ℝ) (y : E) : ℝ := ‖y‖^2 / (2*r^2)

def linearLogPartition (μ : Measure E) (r : ℝ) (y : E) : ℝ :=
  Real.log (partition μ r y) + quadratic r y

private def prefactor (E : Type*) [AddCommGroup E] [Module ℝ E] (r : ℝ) : ℝ :=
  ((Real.sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem prefactor_pos {r : ℝ} (hr : 0 < r) : 0 < prefactor E r := by
  unfold prefactor
  positivity

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_exponent (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (y : E) : Integrable (fun z => Real.exp (exponent r y z)) μ := by
  have hc : Continuous (fun z => Real.exp (exponent r y z)) := by unfold exponent; fun_prop
  refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_zero, Real.exp_le_exp]
  unfold exponent
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exponent_linear (r : ℝ) (y z : E) :
    exponent r y z + quadratic r y = inner ℝ z y / r^2 - ‖z‖^2/(2*r^2) := by
  unfold exponent quadratic
  rw [norm_sub_sq_real]
  by_cases hr : r = 0
  · simp [hr]
  · field_simp; ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The quadratic observation center contributes only a normalizing
constant, so the true posterior measure equals the linear tilt. -/
theorem posterior_eq_linear_tilt (μ : Measure E) (r : ℝ) (y : E) :
    posterior μ r y = μ.tilted (fun z => inner ℝ z y/r^2 - ‖z‖^2/(2*r^2)) := by
  have he : (fun z => inner ℝ z y/r^2 - ‖z‖^2/(2*r^2)) =
      fun z => exponent r y z + quadratic r y :=
    funext (fun z => (exponent_linear r y z).symm)
  rw [he]
  change μ.tilted (exponent r y) = μ.tilted (fun z => exponent r y z + quadratic r y)
  unfold Measure.tilted
  simp_rw [Real.exp_add, integral_mul_const]
  congr 1
  funext z
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']

omit [FiniteDimensional ℝ E] in
/-- This is the actual linear-tilt log normalizer, parameterized by y
(rather than by y/r²). -/
theorem linearLogPartition_eq_log_integral (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y : E) :
    linearLogPartition μ r y =
      Real.log (∫ z, Real.exp (inner ℝ z y/r^2 - ‖z‖^2/(2*r^2)) ∂μ) := by
  have hp : 0 < partition μ r y := integral_exp_pos (integrable_exponent μ hr y)
  simp_rw [← exponent_linear, Real.exp_add, integral_mul_const]
  change Real.log (partition μ r y) + quadratic r y =
    Real.log (partition μ r y * Real.exp (quadratic r y))
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]

omit [FiniteDimensional ℝ E] in
private theorem as_smoothed (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) :
    linearLogPartition μ r = fun y => quadratic r y - smoothedPotential μ r y -
      Real.log (prefactor E r) := by
  funext y
  have hp : 0 < partition μ r y := integral_exp_pos (integrable_exponent μ hr y)
  have hs : smoothedPotential μ r y = -Real.log (prefactor E r * partition μ r y) := by
    unfold smoothedPotential prefactor partition exponent
    simp_rw [norm_sub_rev y]
  rw [hs, Real.log_mul (prefactor_pos (E:=E) hr).ne' hp.ne']
  unfold linearLogPartition
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem quadratic_deriv {r : ℝ} (hr : 0 < r) (y : E) :
    HasFDerivAt (quadratic r) ((r^2)⁻¹ • innerSL ℝ y) y := by
  convert (((hasFDerivAt_id y).norm_sq).const_mul ((2*r^2)⁻¹)) using 1
  · funext z
    simp [quadratic, div_eq_mul_inv, mul_comm]
  · ext v
    simp [innerSL_apply_apply]
    field_simp [hr.ne']

private theorem partition_fderiv (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) :
    fderiv ℝ (linearLogPartition μ r) = fun y =>
      (r^2)⁻¹ • innerSL ℝ y - fderiv ℝ (smoothedPotential μ r) y := by
  funext y
  rw [as_smoothed μ hr]
  have hb := (quadratic_deriv hr y).sub
    ((smoothedPotential_contDiff μ hr).differentiable (by norm_num) y).hasFDerivAt
  exact (hb.sub_const (Real.log (prefactor E r))).fderiv

theorem linearLogPartition_contDiff (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) : ContDiff ℝ 2 (linearLogPartition μ r) := by
  rw [as_smoothed μ hr]
  have hq : ContDiff ℝ 2 (quadratic r : E → ℝ) := by
    exact (contDiff_id.norm_sq (𝕜:=ℝ)).div_const _
  exact (hq.sub (smoothedPotential_contDiff μ hr)).sub contDiff_const

theorem linearLogPartition_deriv (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (y v : E) :
    fderiv ℝ (linearLogPartition μ r) y v =
      inner ℝ (∫ z, z ∂(posterior μ r y)) v / r^2 := by
  rw [partition_fderiv μ hr]
  have hs := (gaussian_convolution_derivatives μ (sq_pos_of_pos hr)
      (prefactor_pos (E:=E) hr)).2.1 y v
  change fderiv ℝ (smoothedPotential μ r) y v =
    inner ℝ (y - ∫ z, z ∂(posterior μ r y)) v / r^2 at hs
  simp only [sub_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, hs, inner_sub_left]
  ring

theorem linearLogPartition_hessian (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (y v w : E) :
    fderiv ℝ (fderiv ℝ (linearLogPartition μ r)) y v w =
      (r^4)⁻¹ * covarianceBilin (posterior μ r y) v w := by
  rw [partition_fderiv μ hr]
  have ha : HasFDerivAt (fun t : E => (r^2)⁻¹ • innerSL ℝ t)
      ((r^2)⁻¹ • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) y :=
    ((r^2)⁻¹ • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).hasFDerivAt
  have hb := ((smoothedPotential_contDiff μ hr).fderiv_right (m:=1) (by norm_num)).differentiable_one y
  have hc := (ha.sub hb.hasFDerivAt).fderiv
  change fderiv ℝ (fun t => (r^2)⁻¹ • innerSL ℝ t -
    fderiv ℝ (smoothedPotential μ r) t) y = _ at hc
  rw [hc]
  change (r^2)⁻¹ * inner ℝ v w - fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) y v w = _
  rw [posterior_hessian_eq μ hr]
  ring

omit [FiniteDimensional ℝ E] in
/-- Normalized Radon–Nikodym log ratio under the true left posterior. -/
theorem posterior_llr (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (y y' : E) :
    llr (posterior μ r y) (posterior μ r y') =ᵐ[posterior μ r y]
      fun z => linearLogPartition μ r y' - linearLogPartition μ r y -
        inner ℝ z (y'-y)/r^2 := by
  let f := exponent r y
  let g := exponent r y'
  have hf := integrable_exponent μ hr y
  have hg := integrable_exponent μ hr y'
  let _ : IsProbabilityMeasure (μ.tilted g) := isProbabilityMeasure_tilted hg
  have hmeas : Measurable f := by unfold f exponent; fun_prop
  have hl := llr_tilted_left (μ:=μ) (ν:=μ.tilted g) (f:=f)
    (absolutelyContinuous_tilted hg) hf hmeas.aemeasurable
  have hright := llr_tilted_right (μ:=μ) (ν:=μ) (f:=g)
    Measure.AbsolutelyContinuous.rfl hg
  apply (tilted_absolutelyContinuous μ f).ae_eq
  filter_upwards [hl, hright, llr_self μ] with z h1 h2 h3
  change llr (μ.tilted f) (μ.tilted g) z = _
  rw [h1, h2, h3]
  change f z - Real.log (partition μ r y) + (-g z + Real.log (partition μ r y') + 0) =
    linearLogPartition μ r y' - linearLogPartition μ r y - inner ℝ z (y'-y)/r^2
  have he₁ := exponent_linear r y z
  have he₂ := exponent_linear r y' z
  change f z + quadratic r y = _ at he₁
  change g z + quadratic r y' = _ at he₂
  unfold linearLogPartition
  rw [inner_sub_right, sub_div]
  linarith only [he₁, he₂]

/-- This is the real KL of the actual tilted probability measures, not
a surrogate Bregman cost. Finiteness is proved separately. -/
theorem posterior_kl_eq_bregman (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (y y' : E) :
    let q := klDiv (posterior μ r y) (posterior μ r y')
    q ≠ ⊤ ∧ q.toReal = linearLogPartition μ r y' - linearLogPartition μ r y -
      fderiv ℝ (linearLogPartition μ r) y (y'-y) := by
  let P := posterior μ r y
  let P' := posterior μ r y'
  have hprob := (gaussian_convolution_derivatives μ (sq_pos_of_pos hr)
    (prefactor_pos (E:=E) hr)).1
  have hp : IsProbabilityMeasure P := (hprob y).1
  have hp' : IsProbabilityMeasure P' := (hprob y').1
  have hi : Integrable id P := (hprob y).2.integrable (by norm_num)
  have hre := posterior_llr μ hr y y'
  have ha : P ≪ P' := (tilted_absolutelyContinuous μ (exponent r y)).trans
    (absolutelyContinuous_tilted (integrable_exponent μ hr y'))
  let b := linearLogPartition μ r y' - linearLogPartition μ r y
  let v := y'-y
  let L : E →L[ℝ] ℝ := innerSL ℝ v
  have hinner (z : E) : L z = inner ℝ z v := by
    simpa only [L, innerSL_apply_apply] using real_inner_comm z v
  have hLi : Integrable (fun z => L z / r^2) P := (L.integrable_comp hi).div_const _
  have hrep : Integrable (fun z => b - L z / r^2) P := (integrable_const _).sub hLi
  have he : llr P P' =ᵐ[P] fun z => b - L z / r^2 := by
    simpa only [b, v, hinner] using hre
  refine ⟨klDiv_ne_top ha (hrep.congr he.symm), ?_⟩
  change (klDiv P P').toReal = b - fderiv ℝ (linearLogPartition μ r) y v
  have hLi' : L (∫ z, z ∂P) = ∫ z, L z ∂P := by
    simpa only [id_eq, Function.comp_apply] using (L.integral_comp_comm hi).symm
  rw [toReal_klDiv_of_measure_eq ha (by simp), integral_congr_ae he,
    integral_sub (integrable_const _) hLi, integral_const, probReal_univ, one_smul,
    integral_div, ← hLi', hinner, linearLogPartition_deriv μ hr]

private theorem scalar_upper_tangent {f g h : ℝ → ℝ}
    (hd₁ : ∀ t, HasDerivAt f (g t) t) (hd₂ : ∀ t, HasDerivAt g (h t) t)
    (h₂ : ∀ t, h t ≤ 0) : f 1 - f 0 ≤ g 0 := by
  obtain ⟨a, ha, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t _ => (hd₁ t).continuousAt.continuousWithinAt) (fun t _ => hd₁ t)
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope g h ha.1
    (fun s _ => (hd₂ s).continuousAt.continuousWithinAt) (fun s _ => hd₂ s)
  rw [sub_zero, eq_div_iff ha.1.ne'] at ht
  norm_num at he
  nlinarith only [he, ht, mul_nonpos_of_nonpos_of_nonneg (h₂ t) ha.1.le]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The exact factor 1/2 from deterministic line differentiation. -/
theorem bregman_upper {f : E → ℝ} {M : ℝ} (hcd : ContDiff ℝ 2 f)
    (hH : ∀ y v : E, fderiv ℝ (fderiv ℝ f) y v v ≤ M*‖v‖^2) (x y : E) :
    f y - f x - fderiv ℝ f x (y-x) ≤ M*‖y-x‖^2/2 := by
  let v := y-x
  let c := M*‖v‖^2
  let q := fun t : ℝ => f (x+t • v)-c/2*t^2
  let g := fun t : ℝ => fderiv ℝ f (x+t • v) v-c*t
  let h := fun t : ℝ => fderiv ℝ (fderiv ℝ f) (x+t • v) v v-c
  have hd := hcd.differentiable (by norm_num)
  have hdd := (hcd.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hd₁ (t : ℝ) : HasDerivAt q (g t) t := by
    have hq : HasDerivAt (fun s : ℝ => c/2*s^2) (c*t) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul (c/2) using 1
      norm_num [id_eq]
      ring
    simpa only [q, g, Function.comp_def] using!
      ((hd _).hasFDerivAt.comp_hasDerivAt t (hl t)).sub hq
  have hd₂ (t : ℝ) : HasDerivAt g (h t) t := by
    have hz := ((hdd _).hasFDerivAt.comp_hasDerivAt t (hl t)).clm_apply (hasDerivAt_const t v)
    simpa [g, h, Function.comp_def] using! hz.sub ((hasDerivAt_id t).const_mul c)
  have ht := scalar_upper_tangent hd₁ hd₂ (fun t => sub_nonpos.mpr (hH (x+t • v) v))
  simp [q, g, v] at ht
  dsimp [c, v] at ht
  rw [map_sub]
  linarith

/-- Upper half of Eq. (posterior-lipschitz) for actual normalized
Gaussian posterior fibers. The linear covariance bound is the sole
analytic premise beyond a prior probability measure and r>0. -/
theorem posterior_kl_upper (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r)
    (hCov : ∀ y v : E, covarianceBilin (posterior μ r y) v v ≤ r^2*‖v‖^2)
    (y y' : E) :
    klDiv (posterior μ r y) (posterior μ r y') ≤
      ENNReal.ofReal (‖y'-y‖^2/(2*r^2)) := by
  have hH (x v : E) : fderiv ℝ (fderiv ℝ (linearLogPartition μ r)) x v v ≤
      (r^2)⁻¹ * ‖v‖^2 := by
    rw [linearLogPartition_hessian μ hr]
    have hp := mul_le_mul_of_nonneg_left (hCov x v) ((show 0 ≤ (r^4)⁻¹ by positivity))
    have hcoeff : (r^4)⁻¹ * r^2 = (r^2)⁻¹ := by field_simp [hr.ne']
    rwa [← mul_assoc, hcoeff] at hp
  obtain ⟨hf, he⟩ := posterior_kl_eq_bregman μ hr y y'
  have hbound := bregman_upper (linearLogPartition_contDiff μ hr) hH y y'
  have hvalue : (r^2)⁻¹ * ‖y'-y‖^2/2 = ‖y'-y‖^2/(2*r^2) := by
    field_simp [hr.ne']
  rw [← ENNReal.ofReal_toReal hf, he]
  exact ENNReal.ofReal_le_ofReal (hvalue ▸ hbound)

/-- A nonnegative observation Hessian gives the same KL bound. In
particular this is the direct input available after Gibbs curvature. -/
theorem posterior_kl_upper_of_hessian_nonneg (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r)
    (hH : ∀ y v : E, 0 ≤ fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) y v v)
    (y y' : E) :
    klDiv (posterior μ r y) (posterior μ r y') ≤ ENNReal.ofReal (‖y'-y‖^2/(2*r^2)) := by
  refine posterior_kl_upper μ hr (fun x v => ?_) y y'
  have h := hH x v
  rw [posterior_hessian_eq μ hr, real_inner_self_eq_norm_sq, sub_nonneg] at h
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le 4)
  have hcoeff : r^4 * (r^2)⁻¹ = r^2 := by field_simp [hr.ne']
  rwa [← mul_assoc, mul_inv_cancel₀ (pow_pos hr 4).ne', one_mul, ← mul_assoc, hcoeff] at h'

end
end ColdStartV13.PosteriorKL
