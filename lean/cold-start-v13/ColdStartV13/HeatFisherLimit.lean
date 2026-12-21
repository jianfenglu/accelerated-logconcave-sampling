import ColdStartV13.HeatPositiveCurvatureDeBruijn
import ColdStartV13.HeatMixedJets

/-!
# Pointwise time regularity and Fatou for the actual heat Fisher integrand

The Gaussian time score jets regularize directional scores independently
of all prior moments. Fatou yields lower semicontinuity of the extended
relative Fisher on strictly positive times, but not left-continuity.
-/

namespace ColdStartV13.HeatFisherLimit

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatMixedJets
open ColdStartV13.RelativeDeBruijn ColdStartV13.HeatEntropyDrop
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "checked_fisher_squared_directions%" : term => do
  let mod := `ColdStartV13.RelativeDeBruijn
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `squared_sum_directions))

/-- Convolution makes the actual pointwise relative Fisher integrand
continuous in the strictly positive variance parameter, no prior moments. -/
theorem fisherDensity_continuousAt_time (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {v : ℝ} (hv : 0 < v) (y : E) :
    ContinuousAt (fun t => fisherDensity (density p t) (density q t) y) v := by
  let b := stdOrthonormalBasis ℝ E
  let S := fun t i => directional (fun z => Real.log (density p t z)) (b i) y -
    directional (fun z => Real.log (density q t z)) (b i) y
  have hS (i) : ContinuousAt (fun t => S t i) v :=
    ((log_density_directional_time_hasDerivAt p hv y (b i)).continuousAt).sub
      ((log_density_directional_time_hasDerivAt q hv y (b i)).continuousAt)
  have hM : (fun t => density p t y*(∑ i, (S t i)^2)) =ᶠ[𝓝 v]
      (fun t => fisherDensity (density p t) (density q t) y) := by
    filter_upwards [Ioi_mem_nhds hv] with t ht
    have ht' : 0 < t := ht
    have hp := gaussian_density_contDiff_pos p ht'
    have hq := gaussian_density_contDiff_pos q ht'
    have he (i) : S t i = directional (logRatio (density p t) (density q t)) (b i) y := by
      unfold S directional logRatio
      rw [fderiv_fun_sub ((hp.1.differentiable (by norm_num) y).log (hp.2 y).ne')
        ((hq.1.differentiable (by norm_num) y).log (hq.2 y).ne'), sub_apply]
    simp_rw [he]
    rw [fisherDensity,(checked_fisher_squared_directions%) b]
  have hs : ContinuousAt (fun t => ∑ i, (S t i)^2) v :=
    tendsto_finsetSum Finset.univ (fun i _ => (hS i).pow 2)
  have hC := (density_time_hasDerivAt p hv y).continuousAt.mul hs
  exact hC.congr hM

/-- The extended Fisher integral, without a Bochner-integrability convention
at infinity. Its positive-time values are the actual score energy. -/
def extendedHeatFisher (p q : Measure E) (v : ℝ) : ℝ≥0∞ :=
  if 0 < v then
    ∫⁻ y, ENNReal.ofReal (fisherDensity (density p v) (density q v) y) ∂(volume : Measure E)
  else 0

/-- Actual heat Fisher is lower semicontinuous at every strictly positive
time, by Fatou and the genuine pointwise Gaussian time jets. -/
theorem extendedHeatFisher_lowerSemicontinuousAt (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {v : ℝ} (hv : 0 < v) :
    LowerSemicontinuousAt (extendedHeatFisher p q) v := by
  let F := fun t y => if 0 < t then ENNReal.ofReal (fisherDensity (density p t) (density q t) y) else 0
  have hF (t : ℝ) : Measurable (F t) := by
    by_cases ht : 0 < t
    · simp only [F,ite_eq_left ht,fisherDensity]
      exact (((gaussian_density_contDiff_pos p ht).1.continuous.measurable).mul
        ((measurable_fderiv ℝ (logRatio (density p t) (density q t))).norm.pow_const 2)).ennreal_ofReal
    · simp only [F,ite_eq_right ht]
      exact measurable_const
  have hFt (y : E) : Tendsto (fun t => F t y) (𝓝 v) (𝓝 (F v y)) := by
    simp only [F,ite_eq_left hv]
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (fisherDensity_continuousAt_time p q hv y)).congr'
    filter_upwards [Ioi_mem_nhds hv] with t ht
    simp only [ite_eq_left (show 0 < t from ht),Function.comp_def]
  have hI (t : ℝ) : (∫⁻ y, F t y ∂(volume : Measure E)) = extendedHeatFisher p q t := by
    by_cases ht : 0 < t
    · simp [F,extendedHeatFisher,ht]
    · simp [F,extendedHeatFisher,ht]
  rw [lowerSemicontinuousAt_iff_le_liminf]
  have hf := lintegral_liminf_le (μ:=(volume : Measure E)) (u:=𝓝 v) hF
  simp_rw [fun y => (hFt y).liminf_eq,hI] at hf
  exact hf

end
end ColdStartV13.HeatFisherLimit
