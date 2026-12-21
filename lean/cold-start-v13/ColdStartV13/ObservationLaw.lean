import ColdStartV13.PosteriorCore
import ColdStartV13.Reuse.Samplinglib.GaussianAugmentation

open MeasureTheory ProbabilityTheory
open ColdStartV13.Reuse.Samplinglib.GaussianAugmentation
open ColdStartV13.Reuse.Samplinglib.RadonNikodym
open scoped ENNReal ProbabilityTheory

namespace ColdStartV13.GaussianPosterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The joint law of `(Y,A)`, for `A ∼ μ` independent of `Z ∼ N(0,I)`
and with `Y = A + rZ`. Put the observation first for disintegration. -/
noncomputable def observationJoint (μ : Measure E) (r : ℝ) : Measure (E × E) :=
  (μ.prod (stdGaussian E)).map (fun p => (p.1 + r • p.2, p.1))

theorem observationJoint_density (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    observationJoint μ r = ((volume : Measure E).prod μ).withDensity
      (fun p : E × E => ENNReal.ofReal (prefactor E r * weight r p.1 p.2)) := by
  have ha := augmentation_eq_withDensity μ (r^2) (sq_pos_of_pos hr)
  rw [Real.sqrt_sq hr.le] at ha
  let S : E × E ≃ᵐ E × E := MeasurableEquiv.prodComm
  have hforward : Measurable (fun p : E × E => (p.1, p.1 + r • p.2)) := by fun_prop
  have hmap : observationJoint μ r =
      ((μ.prod (stdGaussian E)).map (fun p => (p.1, p.1 + r • p.2))).map S := by
    exact (Measure.map_map S.measurable hforward).symm
  rw [hmap, ha,
    measurableEquiv_map_withDensity S _ (by fun_prop)]
  change ((μ.prod volume).map Prod.swap).withDensity _ = _
  rw [Measure.prod_swap]
  congr 1
  funext p
  change ENNReal.ofReal (prefactor E r * Real.exp (-‖p.1-p.2‖^2/(2*r^2))) =
    ENNReal.ofReal (prefactor E r * weight r p.1 p.2)
  rw [weight, norm_sub_rev p.1 p.2]

/-- Exact factorization of the Gaussian joint law. This exhibits the
explicit normalized tilt as a regular conditional law of `A` given `Y`. -/
theorem observationJoint_disintegrates (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    observationJoint μ r =
      ((volume : Measure E).withDensity (marginalDensity μ r)) ⊗ₘ posteriorKernel μ r := by
  rw [explicit_compProd_posterior μ hr, observationJoint_density μ hr]

/-- Exact pushforward law of `A+rZ`, with its normalized density. -/
theorem observationMarginal_density (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    (μ.prod (stdGaussian E)).map (fun p => p.1 + r • p.2) =
      (volume : Measure E).withDensity (marginalDensity μ r) := by
  have : IsMarkovKernel (posteriorKernel μ r) := posteriorKernel_markov μ hr
  have hproj : (observationJoint μ r).fst =
      (μ.prod (stdGaussian E)).map (fun p => p.1 + r • p.2) := by
    unfold observationJoint Measure.fst
    rw [Measure.map_map measurable_fst (by fun_prop)]
    rfl
  rw [← hproj, observationJoint_disintegrates μ hr, Measure.fst_compProd]

/-- The posterior tilt kernel is a disintegration over the *actual*
measurement marginal, not merely over a candidate density. -/
theorem observationJoint_disintegrates_fst (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    observationJoint μ r = (observationJoint μ r).fst ⊗ₘ posteriorKernel μ r := by
  have : IsMarkovKernel (posteriorKernel μ r) := posteriorKernel_markov μ hr
  rw [observationJoint_disintegrates μ hr, Measure.fst_compProd]

/-- Averaging the exact posterior over the generated measurement recovers
the prior; this is the stationary decoder identity used by v13. -/
theorem posterior_mix_recovers_prior (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    posteriorKernel μ r ∘ₘ
      ((μ.prod (stdGaussian E)).map (fun p => p.1 + r • p.2)) = μ := by
  have : IsMarkovKernel (posteriorKernel μ r) := posteriorKernel_markov μ hr
  rw [observationMarginal_density μ hr, ← Measure.snd_compProd,
    ← observationJoint_disintegrates μ hr]
  unfold observationJoint Measure.snd
  rw [Measure.map_map measurable_snd (by fun_prop)]
  change (μ.prod (stdGaussian E)).map Prod.fst = μ
  simp

end ColdStartV13.GaussianPosterior
