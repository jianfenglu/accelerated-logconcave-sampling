import ColdStartV13.ForceMixing

/-!
# Center derivatives of the exact gain-law likelihood and posterior force

The reported log likelihood is the density in Eq. (obs) against the
standard Gaussian row law. The force derivative here is at a fixed
observation and smoothing radius. Differentiating a moving transported
observation, local clocks, and the mixed parameter time integral requires
additional results.
-/
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianObservation
open ColdStartV13.GaussianObservationTwo ColdStartV13.ForceMixing
open scoped NNReal

namespace ColdStartV13.ObservationDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem normalizer_positive (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) (y : E) :
    0 < normalizer μ r y := by
  have h : Continuous (weight r y) := by unfold weight; fun_prop
  have hi : Integrable (weight r y) μ := by
    apply Integrable.of_bound h.stronglyMeasurable.aestronglyMeasurable 1
    filter_upwards with a
    unfold weight
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  exact integral_exp_pos hi

noncomputable def densityValue (μ : Measure E) (r : ℝ) (y : E) : ℝ :=
  prefactor E r * normalizer μ r y

omit [FiniteDimensional ℝ E] in
private theorem densityValue_pos (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (y : E) : 0 < densityValue μ r y := by
  have hp : 0 < prefactor E r := by unfold prefactor; positivity
  exact mul_pos hp (normalizer_positive μ r y)

omit [FiniteDimensional ℝ E] in
private theorem smoothedPotential_eq_log_value (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y : E) :
    smoothedPotential μ r y = -Real.log (densityValue μ r y) := by
  rw [smoothedPotential_eq_negLogDensity μ hr, marginalDensity]
  change -Real.log ((ENNReal.ofReal (densityValue μ r y)).toReal) = -Real.log (densityValue μ r y)
  rw [ENNReal.toReal_ofReal (densityValue_pos μ hr y).le]

/-- Base-center log-density derivative, at fixed displayed observation
and hence fixed relative shift. This is the density-score input stated
directly after Eq. (variation). -/
theorem gain_logDensity_hasGradientAt {F : E → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ≥0}
    (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x d : E) :
    let μ := gibbs F
    HasGradientAt
      (fun x => Real.log ((ENNReal.ofReal (densityValue μ t (x+d) / densityValue μ r x)).toReal))
      (meanForce μ F r x - meanForce μ F t (x+d)) x := by
  intro μ
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  have hD (s : ℝ) (hs : 0 < s) (y : E) : HasGradientAt (smoothedPotential μ s) (meanForce μ F s y) y := by
    rw [meanForce_eq_gradient_smoothed hF hL hZ hs y]
    exact ((smoothedPotential_contDiff μ hs).differentiable (by norm_num) y).hasGradientAt
  have hf := (hD r hr x).hasFDerivAt
  have hg := (hD t ht (x+d)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const d)
  rw [ContinuousLinearMap.comp_id] at hg
  have hh := hf.sub hg
  rw [← map_sub] at hh
  change HasFDerivAt _ _ _
  apply hh.congr_of_eventuallyEq
  filter_upwards with a
  rw [ENNReal.toReal_ofReal (div_nonneg (densityValue_pos μ ht _).le (densityValue_pos μ hr _).le),
    Real.log_div (densityValue_pos μ ht _).ne' (densityValue_pos μ hr _).ne']
  change _ = smoothedPotential μ r a - smoothedPotential μ t (a+d)
  rw [smoothedPotential_eq_log_value μ hr, smoothedPotential_eq_log_value μ ht]
  ring

theorem scalar_gain_logDensity_hasGradientAt {F : E → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ≥0}
    (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : E) (g : ℝ) (z : E) :
    let μ := gibbs F
    HasGradientAt (fun x => Real.log ((likelihoodRatio μ x r g s z).toReal))
      (meanForce μ F r x - meanForce μ F (r*s) (shiftedCenter x r g z)) x :=
  gain_logDensity_hasGradientAt hF hL hZ hr (mul_pos hr hs) x ((r*g) • z)

theorem pair_gain_logDensity_hasGradientAt {F : E → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ≥0}
    (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    {r g₁ g₂ : ℝ} (hr : 0 < r) (hg : g₁^2+g₂^2 < 1) (x : E) (z : E × E) :
    let μ := gibbs F
    let t := r*noiseScale g₁ g₂
    let d := r • (g₁ • z.1 + g₂ • z.2)
    HasGradientAt (fun x => Real.log ((pairLikelihoodRatio μ x r g₁ g₂ z).toReal))
      (meanForce μ F r x - meanForce μ F t (x+d)) x := by
  intro μ t d
  have hs : 0 < noiseScale g₁ g₂ := Real.sqrt_pos.mpr (by
    unfold gainNorm
    rw [Real.sq_sqrt (by positivity)]
    linarith)
  simp only [pairLikelihoodRatio_formula]
  exact gain_logDensity_hasGradientAt hF hL hZ hr (mul_pos hr hs) x d

/-- Exact mean-force derivative for the true Gibbs posterior, with the
Hessian of the actual normalized smoothed potential. This concerns the
center argument and holds for C¹ (not C²) input with a Lipschitz gradient. -/
theorem meanForce_hasFDerivAt {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (x : E) :
    let μ := gibbs F
    HasFDerivAt (meanForce μ F r)
      ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) x)) x := by
  intro μ
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  have hdiff := ((smoothedPotential_contDiff μ hr).fderiv_right (m:=1) (by norm_num)).differentiable_one x
  have he (z : E) : (toDual ℝ E).symm (fderiv ℝ (smoothedPotential μ r) z) = meanForce μ F r z := by
    rw [meanForce_eq_gradient_smoothed hF hL hZ hr z]
    have hd := congrFun (@toDual_comp_gradient ℝ E _ _ _ _ (smoothedPotential μ r)) z
    change toDual ℝ E (gradient (smoothedPotential μ r) z) = _ at hd
    exact (LinearIsometryEquiv.symm_apply_eq _).mpr hd.symm
  let D := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  apply (D.hasFDerivAt.comp x hdiff.hasFDerivAt).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun z => (he z).symm

/-- The raw variance of the two-row posterior is stationary in the second
gain at zero (first gain held fixed). -/
theorem variance_second_gain_hasDerivAt (r t : ℝ) :
    HasDerivAt (fun θ : ℝ => r^2*(1-t^2-θ^2)) 0 0 := by
  simpa using (((hasDerivAt_id (0:ℝ)).pow 2).const_sub (1-t^2)).const_mul (r^2)

/-- The center contribution to the first derivative in the reading
construction. The supplied moving mark need only be differentiable at
zero; its derivative cancels from the center velocity. This theorem fixes
the radius and the displayed terminal observation, so is not a claim about
differentiability in radius or along the full transported path. -/
theorem meanForce_first_center_perturbation {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (x : E) (r : ℝ) (A : ℝ → E) (A' : E)
    (hA : HasDerivAt A A' 0) :
    let μ := gibbs F
    let D := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ (smoothedPotential μ t)) x)
    HasDerivAt (fun θ => meanForce μ F t (x + (r*θ) • A θ)) (D (r • A 0)) 0 := by
  intro μ D
  have hθ := (hasDerivAt_id (0:ℝ)).const_mul r
  have hc : HasDerivAt (fun θ => x + (r*θ) • A θ) (r • A 0) 0 := by
    simpa using (hθ.smul hA).const_add x
  exact (meanForce_hasFDerivAt hF hL hZ ht x).comp_hasDerivAt_of_eq 0 hc (by simp)


end ColdStartV13.ObservationDerivatives
