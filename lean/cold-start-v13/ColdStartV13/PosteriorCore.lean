import ColdStartV13.GaussianConvolution
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Explicit Gaussian posterior kernel

The locally normalized prior tilt is a Markov kernel and factors
the explicit likelihood-weighted product law with its observation law.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace ColdStartV13.GaussianPosterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

noncomputable def weight (r : ℝ) (y a : E) : ℝ :=
  Real.exp (-‖a-y‖^2/(2*r^2))

noncomputable def normalizer (μ : Measure E) (r : ℝ) (y : E) : ℝ :=
  ∫ a, weight r y a ∂μ

noncomputable def prefactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) : ℝ := ((Real.sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ E

noncomputable def posteriorDensity (μ : Measure E) (r : ℝ) (y a : E) : ℝ≥0∞ :=
  ENNReal.ofReal (weight r y a / normalizer μ r y)

noncomputable def marginalDensity (μ : Measure E) (r : ℝ) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (prefactor E r * normalizer μ r y)

noncomputable def posteriorKernel (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) :
    Kernel E E :=
  (Kernel.const E μ).withDensity (posteriorDensity μ r)

private theorem normalizer_measurable (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) :
    Measurable (normalizer μ r) := by
  have h : Measurable (fun p : E × E => weight r p.1 p.2) := by
    unfold weight
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem posteriorDensity_measurable (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) :
    Measurable (Function.uncurry (posteriorDensity μ r)) := by
  have hZ := normalizer_measurable μ r
  change Measurable (fun p : E × E =>
    ENNReal.ofReal (weight r p.1 p.2 / normalizer μ r p.1))
  unfold weight
  fun_prop

theorem posteriorKernel_apply (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) (y : E) :
    posteriorKernel μ r y = GaussianConvolution.posterior μ r y := by
  rw [posteriorKernel, Kernel.withDensity_apply _ (posteriorDensity_measurable μ r),
    Kernel.const_apply]
  rfl

theorem posteriorKernel_markov (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) : IsMarkovKernel (posteriorKernel μ r) := by
  have heta : 0 < r^2 := sq_pos_of_pos hr
  have hC : 0 < (1 : ℝ) := zero_lt_one
  have h := (Reuse.Samplinglib.GaussianConvolutionRegularity.gaussian_convolution_derivatives
    μ heta hC).1
  constructor
  intro y
  rw [posteriorKernel_apply]
  exact (h y).1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem normalizer_pos (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y : E) : 0 < normalizer μ r y := by
  have hmeas : Measurable (weight r y) := by
    unfold weight
    fun_prop
  have hi : Integrable (weight r y) μ := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun a => ?_
    unfold weight
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  exact integral_exp_pos hi

omit [FiniteDimensional ℝ E] in
/-- Identifies the smooth integral potential with the negative logarithm
of the displayed normalized density, pointwise in the observation. -/
theorem smoothedPotential_eq_negLogDensity (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y : E) :
    GaussianConvolution.smoothedPotential μ r y =
      -Real.log ((marginalDensity μ r y).toReal) := by
  have hp : 0 < prefactor E r := by unfold prefactor; positivity
  rw [marginalDensity, ENNReal.toReal_ofReal (mul_nonneg hp.le (normalizer_pos μ hr y).le)]
  unfold GaussianConvolution.smoothedPotential normalizer weight prefactor
  simp_rw [norm_sub_rev y]

/-- The normalized observation density and its posterior reconstruct the
explicit likelihood-weighted product law. No kernel or density theorem
about an actual noise generator is assumed here. -/
theorem explicit_compProd_posterior (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    ((volume : Measure E).withDensity (marginalDensity μ r)) ⊗ₘ posteriorKernel μ r =
      ((volume : Measure E).prod μ).withDensity
        (fun p : E × E => ENNReal.ofReal (prefactor E r * weight r p.1 p.2)) := by
  have : IsMarkovKernel ((Kernel.const E μ).withDensity (posteriorDensity μ r)) :=
    posteriorKernel_markov μ hr
  have hZ := normalizer_measurable μ r
  have hm : Measurable (marginalDensity μ r) := by
    unfold marginalDensity
    fun_prop
  unfold posteriorKernel
  rw [Measure.withDensity_compProd_withDensity (κ := Kernel.const E μ) hm
      (posteriorDensity_measurable μ r),
    Measure.compProd_const]
  congr 1
  funext p
  have hp : 0 < prefactor E r := by unfold prefactor; positivity
  have hz := normalizer_pos μ hr p.1
  have hw : 0 ≤ weight r p.1 p.2 := Real.exp_nonneg _
  rw [marginalDensity, posteriorDensity, ← ENNReal.ofReal_mul
    (mul_nonneg hp.le hz.le)]
  congr 1
  field_simp [hz.ne']

end ColdStartV13.GaussianPosterior
