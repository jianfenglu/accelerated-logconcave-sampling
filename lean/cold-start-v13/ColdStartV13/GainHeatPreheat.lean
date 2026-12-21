import ColdStartV13.HeatShortTimeDrops

open MeasureTheory ProbabilityTheory Set Filter
open ColdStartV13.HeatLawSemigroup ColdStartV13.HeatEndpoint ColdStartV13.HeatTail
open ColdStartV13.HeatEquation ColdStartV13.RelativeDeBruijn ColdStartV13.HeatShortTimeDrops
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open scoped ENNReal Topology

open private actual_negLogDensity_eq from ColdStartV13.HeatPositiveCurvatureDeBruijn

namespace ColdStartV13.GainHeatPreheat

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Heat preconditioning and reducing the subsequent variance is an
exact identity of continuous potentials, not just an a.e. density
identification. This permits all center derivatives to be transferred. -/
theorem smoothedPotential_preheat
    (p : Measure E) [IsProbabilityMeasure p] {b q r : ℝ}
    (hb : 0 < b) (hq : 0 < q) (hr : 0 < r) (hvar : b^2+q^2=r^2) :
    smoothedPotential (gibbs (smoothedPotential p b)) q = smoothedPotential p r := by
  let U := smoothedPotential p b
  let p' := heatLaw p (b^2)
  have hb' : 0 < b^2 := sq_pos_of_pos hb
  have hq' : 0 < q^2 := sq_pos_of_pos hq
  have hr' : 0 < r^2 := sq_pos_of_pos hr
  let _ : IsProbabilityMeasure p' := isProbabilityMeasure_heatLaw p (b^2)
  have hp' : p' = gibbs U := by
    simpa only [Real.sqrt_sq hb.le] using (heatLaw_eq_gibbs_smoothed p hb').2
  have hLaw : heatLaw p' (q^2) = heatLaw p (r^2) := by
    change heatLaw (heatLaw p (b^2)) (q^2) = _
    rw [heatLaw_add p hb'.le hq'.le,hvar]
  have hEq : densityLaw volume (density p' (q^2)) = densityLaw volume (density p (r^2)) :=
    (heatLaw_eq_densityLaw p' hq').symm.trans (hLaw.trans (heatLaw_eq_densityLaw p hr'))
  have hA := gaussian_density_contDiff_pos p' hq'
  have hB := gaussian_density_contDiff_pos p hr'
  have ha := hA.1.continuous
  have hb₀ := hB.1.continuous
  have hD : density p' (q^2) = density p (r^2) := by
    have h := (withDensity_eq_iff_of_sigmaFinite ha.measurable.ennreal_ofReal.aemeasurable
      hb₀.measurable.ennreal_ofReal.aemeasurable).mp hEq
    apply (ha.ae_eq_iff_eq volume hb₀).mp
    filter_upwards [h] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hA.2 x).le (hB.2 x).le).mp hx
  have hP₁ : (fun x => -Real.log (density p' (q^2) x)) = smoothedPotential p' q := by
    simpa only [Real.sqrt_sq hq.le] using actual_negLogDensity_eq p' hq'
  have hP₂ : (fun x => -Real.log (density p (r^2) x)) = smoothedPotential p r := by
    simpa only [Real.sqrt_sq hr.le] using actual_negLogDensity_eq p hr'
  change smoothedPotential (gibbs U) q = _
  rw [← hp',← hP₁,← hP₂,hD]

/-- Preheated Gibbs potential has the exact normalization inherited
from the probability law of Gaussian addition. -/
theorem preheat_partition
    (p : Measure E) [IsProbabilityMeasure p] {b : ℝ} (hb : 0 < b) :
    Integrable (fun x => Real.exp (-smoothedPotential p b x)) (volume : Measure E) := by
  simpa only [Real.sqrt_sq hb.le] using
    (heatLaw_eq_gibbs_smoothed p (sq_pos_of_pos hb)).1

end
end ColdStartV13.GainHeatPreheat
