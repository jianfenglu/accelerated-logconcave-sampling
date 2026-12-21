import ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity

/-! # Gaussian smoothing at the manuscript radius

This file specializes the checked Samplinglib derivatives to variance
`r^2`, and the exact Gaussian prefactor. It does not identify the
marginal or a conditional version of the resulting law.

In v13 §3 (manuscript lines 420–424), the first equality in
`eq:hessian` is the Hessian formula for this smoothed potential.
The expected-Hessian/score-covariance equality and the curvature bounds
are separate results.
-/

open MeasureTheory ProbabilityTheory
open ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity

namespace ColdStartV13.GaussianConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The prior-relative Gaussian tilt in v13's displayed posterior formula. -/
noncomputable def posterior (μ : Measure E) (r : ℝ) (y : E) : Measure E :=
  μ.tilted (fun a => -‖a-y‖^2/(2*r^2))

/-- Negative log of the normalized Gaussian smoothing (same convention as v13). -/
noncomputable def smoothedPotential (μ : Measure E) (r : ℝ) (y : E) : ℝ :=
  -Real.log ((((Real.sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ E) *
    ∫ a, Real.exp (-‖y-a‖^2/(2*r^2)) ∂μ)

theorem posterior_hessian_eq (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y v w : E) :
    fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) y v w =
      (r^2)⁻¹ * inner ℝ v w - (r^4)⁻¹ * covarianceBilin (posterior μ r y) v w := by
  have heta : 0 < r^2 := sq_pos_of_pos hr
  have hC : 0 < ((Real.sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ E := by positivity
  have h := (gaussian_convolution_derivatives μ heta hC).2.2 y v w
  change fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) y v w =
      inner ℝ v w / r^2 - covarianceBilin (posterior μ r y) v w / (r^2)^2 at h
  rw [h, show (r^2)^2 = r^4 by ring]
  simp only [div_eq_mul_inv, mul_comm]

theorem smoothedPotential_contDiff (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) : ContDiff ℝ 2 (smoothedPotential μ r) := by
  exact gaussian_convolution_integral_potential_c2 μ (sq_pos_of_pos hr) (by positivity)

end ColdStartV13.GaussianConvolution

