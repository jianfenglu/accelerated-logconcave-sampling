import ColdStartV13.SourcePhaseScoreDensity
import ColdStartV13.ComparisonPositionTail
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The retained momentum marginal of a positive-noise input phase
is absolutely continuous with respect to the source reference
standard Gaussian. -/
namespace ColdStartV13.SourceMomentumDensity
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.HeatTail ColdStartV13.GibbsCurvature
open ColdStartV13.ComparisonPositionTail ColdStartV13.SourcePhaseRetained
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem retained_momentum_heat (p : Measure (E×E)) [IsProbabilityMeasure p] (ξ : ℝ) :
    (retainedPrior p ξ).fst =
      (heatLaw p.snd ξ).map (fun y => (Real.sqrt (1+ξ))⁻¹ • y) := by
  let γ := stdGaussian E
  let R := fun y : E => (Real.sqrt (1+ξ))⁻¹ • y
  have hR : Measurable R := by unfold R; fun_prop
  have hG : Measurable (fun z : E×E => z.1+Real.sqrt ξ • z.2) := by fun_prop
  have hM : Measurable (retainMomentum (E:=E) ξ) := by unfold retainMomentum; fun_prop
  have hp := Measure.map_prod_map p γ measurable_snd measurable_id
  rw [Measure.map_id] at hp
  unfold retainedPrior Measure.fst heatLaw Measure.snd
  rw [Measure.map_map measurable_fst hM, hp,
    Measure.map_map hG (measurable_snd.prodMap measurable_id),
    Measure.map_map hR (hG.comp (measurable_snd.prodMap measurable_id))]
  rfl

theorem retained_momentum_ac_stdGaussian (p : Measure (E×E)) [IsProbabilityMeasure p]
    {ξ : ℝ} (hξ : 0 < ξ) : (retainedPrior p ξ).fst ≪ stdGaussian E := by
  have hG := actual_heat_gibbs (Measure.dirac (0:E)) one_pos
  have hVol : (volume : Measure E) ≪ stdGaussian E := by
    rw [← standard_heat_representation,← hG.2.2]
    exact absolutelyContinuous_tilted hG.2.1
  have hp : heatLaw p.snd ξ ≪ (volume : Measure E) := by
    rw [heatLaw_eq_densityLaw p.snd hξ]
    exact withDensity_absolutelyContinuous _ _
  rw [retained_momentum_heat p ξ]
  let r := (Real.sqrt (1+ξ))⁻¹
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne'
  have hm : Measurable (fun y : E => r • y) := measurable_const_smul r
  exact ((hp.map hm).trans (Measure.quasiMeasurePreserving_smul (volume : Measure E) hr).absolutelyContinuous).trans hVol

end
end ColdStartV13.SourceMomentumDensity
