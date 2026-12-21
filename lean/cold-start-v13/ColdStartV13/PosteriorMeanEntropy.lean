import ColdStartV13.PosteriorKL
import ColdStartV13.Reuse.TauCeti.EntropyDual

/-!
# Mean-shift entropy for Gaussian observation posteriors

Pointwise lower bound for v13, Eq. (ct-heat). The argument needs only a
uniform directional covariance bound for Gaussian posterior tilts, not a
transport inequality. The linear exponential moment is exactly a quotient
of two Gaussian posterior normalizers. A curvature bound on that log
normalizer and the Gibbs variational inequality then give the full
quadratic mean-shift cost.

The identity between the mean posterior entropy and the drop of marginal
entropy needs a separate Gaussian disintegration and KL chain rule. This
file does not assert those, the upper bound, or the de Bruijn identity.
-/

namespace ColdStartV13.PosteriorMeanEntropy

open MeasureTheory ProbabilityTheory InformationTheory
open GaussianConvolution PosteriorKL
open ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity
open ColdStartV13.TauCetiPort

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Gibbs variational inequality tested by the optimal linear direction. -/
theorem mean_shift_of_log_mgf {P R : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {c : ℝ} (hc : 0 < c)
    (hP : Integrable id P)
    (hi : ∀ u : E, Integrable (fun z => Real.exp (inner ℝ u z)) R)
    (hMGF : ∀ u : E,
      Real.log (∫ z, Real.exp (inner ℝ u z) ∂R) ≤
        inner ℝ u (∫ z, z ∂R) + ‖u‖^2/(2*c)) :
    ENNReal.ofReal (c/2*‖(∫ z, z ∂P)-(∫ z, z ∂R)‖^2) ≤ klDiv P R := by
  let d := (∫ z, z ∂P)-(∫ z, z ∂R)
  let u := c • d
  let L : E →L[ℝ] ℝ := innerSL ℝ u
  have hL : Integrable (fun z => inner ℝ u z) P := L.integrable_comp hP
  apply le_trans _ (ofReal_integral_sub_log_integral_exp_le_klDiv hL (hi u))
  apply ENNReal.ofReal_le_ofReal
  have hmean : (∫ z, inner ℝ u z ∂P) = inner ℝ u (∫ z, z ∂P) := by
    simpa only [id_eq] using (integral_inner (𝕜 := ℝ) hP u)
  rw [hmean]
  apply le_trans _ (sub_le_sub_left (hMGF u) _)
  rw [sub_add_eq_sub_sub, ← inner_sub_right]
  change c/2*‖d‖^2 ≤ inner ℝ (c • d) d - ‖c • d‖^2/(2*c)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg hc.le]
  apply le_of_eq
  field_simp [hc.ne']
  ring

omit [FiniteDimensional ℝ E] in
private theorem integrable_linear_tilt (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (y : E) :
    Integrable (fun z => Real.exp (inner ℝ z y/r^2 - ‖z‖^2/(2*r^2))) μ := by
  have he (z : E) : inner ℝ z y/r^2 - ‖z‖^2/(2*r^2) =
      ‖y‖^2/(2*r^2) - ‖z-y‖^2/(2*r^2) := by
    rw [norm_sub_sq_real]
    field_simp [hr.ne']
    ring
  have hcts : Continuous (fun z => Real.exp (inner ℝ z y/r^2 - ‖z‖^2/(2*r^2))) := by fun_prop
  refine (integrable_const (Real.exp (‖y‖^2/(2*r^2)))).mono' hcts.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, he]
  exact sub_le_self _ (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem linear_shift {r : ℝ} (hr : 0 < r) (y u : E) :
    (fun z : E => inner ℝ z y/r^2 - ‖z‖^2/(2*r^2)) + (fun z => inner ℝ u z) =
      fun z : E => inner ℝ z (y+r^2 • u)/r^2 - ‖z‖^2/(2*r^2) := by
  funext z
  simp only [Pi.add_apply, inner_add_right, real_inner_smul_right, real_inner_comm u z]
  field_simp [hr.ne']
  ring

omit [FiniteDimensional ℝ E] in
theorem posterior_exp_linear (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (y u : E) :
    Integrable (fun z => Real.exp (inner ℝ u z)) (posterior μ r y) ∧
    Real.log (∫ z, Real.exp (inner ℝ u z) ∂(posterior μ r y)) =
      linearLogPartition μ r (y+r^2 • u) - linearLogPartition μ r y := by
  let f : E → ℝ := fun z => inner ℝ z y/r^2 - ‖z‖^2/(2*r^2)
  let g : E → ℝ := fun z => inner ℝ u z
  have hf := integrable_linear_tilt μ hr y
  have hfg : Integrable (fun z => Real.exp ((f+g) z)) μ :=
    (linear_shift hr y u).symm ▸ integrable_linear_tilt μ hr (y+r^2 • u)
  rw [posterior_eq_linear_tilt]
  change Integrable (fun z => Real.exp (g z)) (μ.tilted f) ∧ _
  constructor
  · rw [integrable_tilted_iff hf]
    simpa only [smul_eq_mul, Pi.add_apply, Real.exp_add] using hfg
  · rw [integral_exp_tilted f g, Real.log_div (integral_exp_pos hfg).ne'
      (integral_exp_pos hf).ne', linearLogPartition_eq_log_integral μ hr,
      linearLogPartition_eq_log_integral μ hr]
    dsimp only [f, g]
    rw [linear_shift hr y u]

/-- Actual Gaussian observation posteriors for arbitrary priors. Uniform
covariance control in the reference posterior family is the only input
beyond the actual normalized tilts. -/
theorem posterior_mean_shift (p ρ : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure ρ] {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hCov : ∀ y v : E, covarianceBilin (posterior ρ r y) v v ≤ c⁻¹*‖v‖^2)
    (y : E) :
    ENNReal.ofReal (c/2*‖(∫ z, z ∂(posterior p r y))-
      (∫ z, z ∂(posterior ρ r y))‖^2) ≤ klDiv (posterior p r y) (posterior ρ r y) := by
  have hp : IsProbabilityMeasure (posterior p r y) :=
    ((gaussian_convolution_derivatives p (sq_pos_of_pos hr) zero_lt_one).1 y).1
  have hρ : IsProbabilityMeasure (posterior ρ r y) :=
    ((gaussian_convolution_derivatives ρ (sq_pos_of_pos hr) zero_lt_one).1 y).1
  have hi : Integrable id (posterior p r y) :=
    ((gaussian_convolution_derivatives p (sq_pos_of_pos hr) zero_lt_one).1 y).2.integrable
      (by norm_num)
  apply mean_shift_of_log_mgf hc hi (fun u => (posterior_exp_linear ρ hr y u).1)
  intro u
  have hH (x v : E) : fderiv ℝ (fderiv ℝ (linearLogPartition ρ r)) x v v ≤
      ((r^4)⁻¹*c⁻¹)*‖v‖^2 := by
    rw [linearLogPartition_hessian ρ hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCov x v) (by positivity)
  have hb := bregman_upper (linearLogPartition_contDiff ρ hr) hH y (y+r^2 • u)
  rw [add_sub_cancel_left, linearLogPartition_deriv ρ hr,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg (sq_nonneg r)] at hb
  have h1 : ((r^4)⁻¹*c⁻¹)*(r^2*‖u‖)^2/2 = ‖u‖^2/(2*c) := by
    field_simp [hr.ne', hc.ne']
  have hs : inner ℝ (∫ z, z ∂(posterior ρ r y)) u = inner ℝ u (∫ z, z ∂(posterior ρ r y)) :=
    real_inner_comm u _
  rw [h1, mul_div_cancel_left₀ _ (sq_pos_of_pos hr).ne', hs] at hb
  rw [(posterior_exp_linear ρ hr y u).2]
  linarith only [hb]

/-- Directional form of the relative output score, under the two actual
normalized Gaussian posterior measures. -/
theorem score_difference_eq (p ρ : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure ρ] {r : ℝ} (hr : 0 < r) (y : E) :
    fderiv ℝ (smoothedPotential ρ r) y - fderiv ℝ (smoothedPotential p r) y =
      (r^2)⁻¹ • innerSL ℝ ((∫ z, z ∂(posterior p r y))-(∫ z, z ∂(posterior ρ r y))) := by
  have hC : 0 < ((Real.sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ E := by positivity
  ext v
  have hp := (gaussian_convolution_derivatives p (sq_pos_of_pos hr) hC).2.1 y v
  have hρ := (gaussian_convolution_derivatives ρ (sq_pos_of_pos hr) hC).2.1 y v
  change fderiv ℝ (smoothedPotential p r) y v =
    inner ℝ (y-(∫ z, z ∂(posterior p r y))) v/r^2 at hp
  change fderiv ℝ (smoothedPotential ρ r) y v =
    inner ℝ (y-(∫ z, z ∂(posterior ρ r y))) v/r^2 at hρ
  simp only [sub_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, hp, hρ, inner_sub_left, div_eq_mul_inv]
  ring

/-- Pointwise contribution to the lower bound in v13 Eq. (ct-heat).
The posterior entropy is at least (1 + h r²) r² / 2 times the squared
relative score of the smoothed densities. -/
theorem lower_ct_heat_posterior (p ρ : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure ρ] {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hCov : ∀ y v : E,
      covarianceBilin (posterior ρ r y) v v ≤ (h+(r^2)⁻¹)⁻¹*‖v‖^2)
    (y : E) :
    ENNReal.ofReal ((1+h*r^2)*r^2/2 *
      ‖fderiv ℝ (smoothedPotential ρ r) y - fderiv ℝ (smoothedPotential p r) y‖^2) ≤
      klDiv (posterior p r y) (posterior ρ r y) := by
  have hpos : 0 < h+(r^2)⁻¹ := by positivity
  rw [score_difference_eq p ρ hr, norm_smul, Real.norm_of_nonneg (by positivity),
    innerSL_apply_norm, mul_pow, ← mul_assoc]
  have hcoeff : (1+h*r^2)*r^2/2*((r^2)⁻¹)^2 = (h+(r^2)⁻¹)/2 := by
    field_simp [hr.ne']; ring
  rw [hcoeff]
  exact posterior_mean_shift p ρ hr hpos hCov y

/-- The sharp lower curvature of the smoothed reference implies the
precise posterior covariance bound needed in the entropy argument. -/
theorem covariance_le_of_smoothed_curvature (ρ : Measure E) [IsProbabilityMeasure ρ]
    {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hH : ∀ y v : E, h/(1+h*r^2)*‖v‖^2 ≤
      fderiv ℝ (fderiv ℝ (smoothedPotential ρ r)) y v v)
    (y v : E) :
    covarianceBilin (posterior ρ r y) v v ≤ (h+(r^2)⁻¹)⁻¹*‖v‖^2 := by
  have hden : 0 < 1+h*r^2 := by positivity
  have hpos : 0 < h+(r^2)⁻¹ := by positivity
  have hb := hH y v
  rw [posterior_hessian_eq ρ hr, real_inner_self_eq_norm_sq] at hb
  have hb' : (r^4)⁻¹ * covarianceBilin (posterior ρ r y) v v ≤
      ((r^2)⁻¹-h/(1+h*r^2))*‖v‖^2 := by
    rw [sub_mul]
    linarith only [hb]
  have hcoeff : (r^2)⁻¹-h/(1+h*r^2) = (r^4)⁻¹*(h+(r^2)⁻¹)⁻¹ := by
    field_simp [hr.ne', hden.ne', hpos.ne']; ring
  rw [hcoeff, mul_assoc] at hb'
  exact le_of_mul_le_mul_left hb' (by positivity)

/-- Lower posterior dissipation from the sharp smoothed curvature input.
No domain smoothness or moment assumptions on the arbitrary input p. -/
theorem lower_ct_heat_posterior_of_smoothed_curvature (p ρ : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure ρ] {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hH : ∀ y v : E, h/(1+h*r^2)*‖v‖^2 ≤
      fderiv ℝ (fderiv ℝ (smoothedPotential ρ r)) y v v)
    (y : E) :
    ENNReal.ofReal ((1+h*r^2)*r^2/2 *
      ‖fderiv ℝ (smoothedPotential ρ r) y - fderiv ℝ (smoothedPotential p r) y‖^2) ≤
      klDiv (posterior p r y) (posterior ρ r y) :=
  lower_ct_heat_posterior p ρ hr hh (covariance_le_of_smoothed_curvature ρ hr hh hH) y

/-- Integrated lower inequality. Here `observation` can be the smoothed
input law; identifying it as such and recognizing the entropy integral
as a drop of marginal relative entropy are separate steps. -/
theorem lower_ct_heat_integral (p ρ observation : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure ρ] {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hH : ∀ y v : E, h/(1+h*r^2)*‖v‖^2 ≤
      fderiv ℝ (fderiv ℝ (smoothedPotential ρ r)) y v v) :
    ENNReal.ofReal ((1+h*r^2)*r^2/2) *
      (∫⁻ y, ENNReal.ofReal
        (‖fderiv ℝ (smoothedPotential ρ r) y - fderiv ℝ (smoothedPotential p r) y‖^2)
        ∂observation) ≤
      ∫⁻ y, klDiv (posterior p r y) (posterior ρ r y) ∂observation := by
  rw [← lintegral_const_mul']
  · refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact lower_ct_heat_posterior_of_smoothed_curvature p ρ hr hh hH y
  · exact ENNReal.ofReal_ne_top

end

end ColdStartV13.PosteriorMeanEntropy
