import ColdStartV13.ObservationLaw
import ColdStartV13.PosteriorMeanEntropy
import ColdStartV13.Reuse.TauCeti.ConditionalKL
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Exact Gaussian-observation entropy decomposition

For the actual joint law of a prior sample and its independent isotropic
Gaussian measurement, relative entropy of the joint is exactly the
prior KL. Decomposing the joint in the reverse direction gives the
smoothed KL plus average posterior KL, with concrete Gaussian measures
and normalized posterior kernels. This closes the lower inequality in
v13 Eq. (ct-heat) given the sharp curvature bound after convolution.
No relative de Bruijn identity or upper bound on entropy loss is proved.
-/

namespace ColdStartV13.HeatEntropyDrop

open MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianConvolution
open ColdStartV13.TauCetiPort ColdStartV13.PosteriorMeanEntropy
open ColdStartV13.Reuse.Samplinglib.GaussianAugmentation
open scoped ProbabilityTheory ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def observedLaw (p : Measure E) (r : ℝ) : Measure E :=
  (observationJoint p r).fst

/-- The marginal used throughout this file is the actual Gaussian observation. -/
theorem observedLaw_eq_map (p : Measure E) (r : ℝ) :
    observedLaw p r = (p.prod (stdGaussian E)).map (fun z => z.1+r • z.2) := by
  unfold observedLaw observationJoint Measure.fst
  rw [Measure.map_map measurable_fst (by fun_prop)]
  rfl

private theorem observedJoint_isProbability (p : Measure E) [IsProbabilityMeasure p] (r : ℝ) :
    IsProbabilityMeasure (observationJoint p r) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Adding the same conditional Gaussian observation does not change the
KL of the joint with the source, even when that KL is infinite. -/
theorem observationJoint_kl_eq (p ρ : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure ρ] (r : ℝ) :
    klDiv (observationJoint p r) (observationJoint ρ r) = klDiv p ρ := by
  have hp : IsProbabilityMeasure (observationJoint p r) := observedJoint_isProbability p r
  have hρ : IsProbabilityMeasure (observationJoint ρ r) := observedJoint_isProbability ρ r
  let f : E × E → E × E := fun z => (z.1+r • z.2, z.1)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  apply le_antisymm
  · have h := klDiv_map_le (p.prod (stdGaussian E)) (ρ.prod (stdGaussian E)) hf
    change klDiv (observationJoint p r) (observationJoint ρ r) ≤ _ at h
    rwa [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left] at h
  · have hs (μ : Measure E) :
        (observationJoint μ r).map Prod.snd = μ := by
      unfold observationJoint
      rw [Measure.map_map measurable_snd hf]
      change (μ.prod (stdGaussian E)).map Prod.fst = μ
      simp
    have h := klDiv_map_le (observationJoint p r) (observationJoint ρ r) measurable_snd
    rwa [hs p, hs ρ] at h

/-- Exact decomposition in the Gaussian observation direction, using the
verified joint disintegration and TauCeti's conditional KL chain rule. -/
theorem klDiv_eq_observed_add_posterior (p ρ : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure ρ] {r : ℝ} (hr : 0 < r) :
    klDiv p ρ = klDiv (observedLaw p r) (observedLaw ρ r) +
      ∫⁻ y, klDiv (posterior p r y) (posterior ρ r y) ∂(observedLaw p r) := by
  have _ : IsProbabilityMeasure (observationJoint p r) := observedJoint_isProbability p r
  have _ : IsProbabilityMeasure (observationJoint ρ r) := observedJoint_isProbability ρ r
  have _ : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  have _ : IsMarkovKernel (posteriorKernel ρ r) := posteriorKernel_markov ρ hr
  have he := klDiv_compProd_eq_add_lintegral (κ:=posteriorKernel p r)
    (η:=posteriorKernel ρ r) (μ:=(observationJoint p r).fst) (ν:=(observationJoint ρ r).fst)
  rw [← observationJoint_disintegrates_fst p hr, ← observationJoint_disintegrates_fst ρ hr,
    observationJoint_kl_eq] at he
  simpa only [observedLaw, posteriorKernel_apply] using he

/-- The exact smoothed relative Fisher integral. The score of the
Gaussian-smoothed prior is the derivative of its log-density, since the
prior has the actual normalized density and hence the checked
`smoothedPotential_eq_negLogDensity` identity applies. -/
def observedFisher (p ρ : Measure E) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal
    (‖fderiv ℝ (smoothedPotential ρ r) y - fderiv ℝ (smoothedPotential p r) y‖^2)
     ∂(observedLaw p r)

/-- V13 lower heat dissipation in extended nonnegative reals. No finite
entropy premise is needed for this additive form. -/
theorem ct_heat_lower_add (p ρ : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure ρ] {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hH : ∀ y v : E, h/(1+h*r^2)*‖v‖^2 ≤
      fderiv ℝ (fderiv ℝ (smoothedPotential ρ r)) y v v) :
    klDiv (observedLaw p r) (observedLaw ρ r) +
      ENNReal.ofReal ((1+h*r^2)*r^2/2)*observedFisher p ρ r ≤ klDiv p ρ := by
  rw [klDiv_eq_observed_add_posterior p ρ hr]
  exact add_le_add_right (lower_ct_heat_integral p ρ (observedLaw p r) hr hh hH) _

/-- V13 lower heat dissipation as a real entropy drop when input KL is
finite. The output Fisher integral is finite, not a vacuous `toReal ∞`. -/
theorem ct_heat_lower (p ρ : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure ρ] {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hH : ∀ y v : E, h/(1+h*r^2)*‖v‖^2 ≤
      fderiv ℝ (fderiv ℝ (smoothedPotential ρ r)) y v v)
    (hk : klDiv p ρ ≠ ⊤) :
    observedFisher p ρ r ≠ ⊤ ∧
      (1+h*r^2)*r^2/2*(observedFisher p ρ r).toReal ≤
      (klDiv p ρ).toReal - (klDiv (observedLaw p r) (observedLaw ρ r)).toReal := by
  let a : ℝ := (1+h*r^2)*r^2/2
  have ha : 0 < a := by dsimp only [a]; positivity
  let D := klDiv (observedLaw p r) (observedLaw ρ r)
  let I := observedFisher p ρ r
  have hle : D + ENNReal.ofReal a*I ≤ klDiv p ρ := ct_heat_lower_add p ρ hr hh hH
  have hD : D ≠ ⊤ := ne_of_lt
    (lt_of_le_of_lt ((le_self_add (a:=D) (b:=ENNReal.ofReal a*I)).trans hle) hk.lt_top)
  have hI : ENNReal.ofReal a*I ≠ ⊤ := ne_of_lt
    (lt_of_le_of_lt ((le_add_self (a:=ENNReal.ofReal a*I) (b:=D)).trans hle) hk.lt_top)
  have hI' : I ≠ ⊤ := by
    intro he
    rw [he, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr ha)] at hI
    exact hI rfl
  refine ⟨hI', ?_⟩
  have ht := ENNReal.toReal_mono hk hle
  rw [ENNReal.toReal_add hD hI, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] at ht
  change a*I.toReal ≤ (klDiv p ρ).toReal-D.toReal
  linarith only [ht]

theorem observedFisher_toReal (p ρ : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure ρ] {r : ℝ} (hr : 0 < r) :
    (observedFisher p ρ r).toReal =
      ∫ y, ‖fderiv ℝ (smoothedPotential ρ r) y - fderiv ℝ (smoothedPotential p r) y‖^2
        ∂(observedLaw p r) := by
  have cP := ((smoothedPotential_contDiff p hr).fderiv_right (m:=1) (by norm_num)).continuous
  have cρ := ((smoothedPotential_contDiff ρ hr).fderiv_right (m:=1) (by norm_num)).continuous
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (((cρ.sub cP).norm.pow 2).aestronglyMeasurable)).symm

/-- Manuscript variance convention: `v` equals the square of the
Gaussian observation radius. The statement uses the actual marginal
law and a Bochner integral of the relative score squared. -/
theorem ct_heat_lower_variance (p ρ : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure ρ] {v h : ℝ} (hv : 0 < v) (hh : 0 ≤ h)
    (hH : ∀ y u : E, h/(1+h*v)*‖u‖^2 ≤
      fderiv ℝ (fderiv ℝ (smoothedPotential ρ (Real.sqrt v))) y u u)
    (hk : klDiv p ρ ≠ ⊤) :
    let r := Real.sqrt v
    (1+h*v)*v/2 *
        (∫ y, ‖fderiv ℝ (smoothedPotential ρ r) y -
          fderiv ℝ (smoothedPotential p r) y‖^2 ∂(observedLaw p r)) ≤
      (klDiv p ρ).toReal - (klDiv (observedLaw p r) (observedLaw ρ r)).toReal := by
  have hr : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hH' : ∀ y u : E, h/(1+h*(Real.sqrt v)^2)*‖u‖^2 ≤
      fderiv ℝ (fderiv ℝ (smoothedPotential ρ (Real.sqrt v))) y u u := by
    simpa only [Real.sq_sqrt hv.le] using hH
  simpa only [Real.sq_sqrt hv.le, observedFisher_toReal p ρ hr] using
    (ct_heat_lower p ρ hr hh hH' hk).2

end

end ColdStartV13.HeatEntropyDrop
