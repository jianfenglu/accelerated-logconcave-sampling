import ColdStartV13.GainHeatTiltLaw
import ColdStartV13.PosteriorMoments

open MeasureTheory Set Filter ProbabilityTheory InnerProductSpace
open scoped Topology ENNReal
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianObservation
open ColdStartV13.GaussianPosterior
open ColdStartV13.GibbsCurvature ColdStartV13.GainHeatTilt ColdStartV13.GainHeatTiltLaw
open private norm_sq_integrable from ColdStartV13.GaussianSobolev
open private pos_normalizer from ColdStartV13.GaussianObservation
open private lipschitz_memLp_of_id from ColdStartV13.PosteriorMoments

namespace ColdStartV13.GainHeatObservationTails

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The true tilted observation has bounded density relative to its
standard-Gaussian reference. The constant is used only to justify tails,
not in quantitative energy bounds. -/
theorem gain_observation_dominated_gaussian
    (μ : Measure (V ι)) [IsProbabilityMeasure μ] (x : V ι)
    {r g s : ℝ} (hr : 0 < r) (hs : 0 < s) (hvar : s^2+g^2=1) :
    (linearObservationJoint μ x r g s).fst ≤
      ENNReal.ofReal (GaussianPosterior.prefactor (V ι) (r*s)/(GaussianPosterior.prefactor (V ι) r*GaussianPosterior.normalizer μ r x)) •
        stdGaussian (V ι) := by
  rw [linearObservation_marginal μ x g hr hs hvar,← withDensity_const]
  apply withDensity_mono
  exact ae_of_all _ fun z => by
    have hNorm : GaussianPosterior.normalizer μ (r*s) (shiftedCenter x r g z) ≤ 1 := by
      unfold GaussianPosterior.normalizer
      have hc : (∫ _ : V ι, (1:ℝ) ∂μ) = 1 := by simp
      rw [← hc]
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · exact ae_of_all _ fun a => Real.exp_nonneg _
      · exact ae_of_all _ fun a => Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hPref (b : ℝ) (hb : 0 < b) : 0 < GaussianPosterior.prefactor (V ι) b := by
      unfold GaussianPosterior.prefactor
      positivity
    unfold likelihoodRatio
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hNorm (hPref _ (mul_pos hr hs)).le).trans_eq (mul_one _))
      (mul_nonneg (hPref _ hr).le (pos_normalizer μ r x).le)

omit [DecidableEq ι] in
/-- Thus the actual tilted observation has all the second moments
needed for weighted cutoff removal, for an arbitrary probability prior. -/
theorem gain_tilted_observation_position_memLp
    (μ : Measure (V ι)) [IsProbabilityMeasure μ] (x : V ι)
    {r g s : ℝ} (hr : 0 < r) (hs : 0 < s) (hvar : s^2+g^2=1) :
    MemLp (id : V ι → V ι) 2 (gibbs (tiltPotential (smoothedPotential μ (r*s)) x (r*g))) := by
  rw [← (gain_tilted_observation_eq_gibbs μ x hr hs hvar).1]
  have hG : MemLp (id : V ι → V ι) 2 (stdGaussian (V ι)) := by
    rw [← ColdStartV13.GaussianSobolev.gaussian_eq_stdGaussian]
    exact (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr norm_sq_integrable
  exact hG.of_measure_le_smul ENNReal.ofReal_ne_top
    (gain_observation_dominated_gaussian μ x hr hs hvar)

omit [DecidableEq ι] in
/-- Any Lipschitz field evaluated in the true tilted law is square
integrable. No uniformity in the normalization constant is needed. -/
theorem gain_tilted_observation_lipschitz_memLp
    (μ : Measure (V ι)) [IsProbabilityMeasure μ] (x : V ι)
    {r g s : ℝ} (hr : 0 < r) (hs : 0 < s) (hvar : s^2+g^2=1)
    {E : Type*} [NormedAddCommGroup E] {f : V ι→E} {L : NNReal} (hL : LipschitzWith L f) :
    MemLp f 2 (gibbs (tiltPotential (smoothedPotential μ (r*s)) x (r*g))) := by
  let _ : IsProbabilityMeasure (gibbs (tiltPotential (smoothedPotential μ (r*s)) x (r*g))) :=
    gibbs_probability (gain_tilted_observation_eq_gibbs μ x hr hs hvar).2
  exact lipschitz_memLp_of_id hL (gain_tilted_observation_position_memLp μ x hr hs hvar)

end
end ColdStartV13.GainHeatObservationTails
