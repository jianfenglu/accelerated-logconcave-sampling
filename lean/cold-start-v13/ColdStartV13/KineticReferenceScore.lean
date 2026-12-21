import ColdStartV13.HeatNoiseScore
import ColdStartV13.HeatTail
import ColdStartV13.EntropyJacobian
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Equality of the real normalized Gibbs and heat densities eliminates
a change-of-reference ambiguity in the source position score. -/
namespace ColdStartV13.KineticReferenceScore
open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.HeatTail ColdStartV13.HeatNoiseScore ColdStartV13.HeatEquation
open ColdStartV13.EntropyJacobian ColdStartV13.GibbsCurvature
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem heat_gibbs_reference_score (p : Measure E) [IsProbabilityMeasure p]
    {v : ℝ} (hv : 0 < v) {V : E→ℝ} (hV : Continuous V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hEq : heatLaw p v = gibbs V) (x : E) :
    logDensityScore p v x = -gradient V x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hheat : heatLaw p v = (volume : Measure E).withDensity (fun y => ENNReal.ofReal (density p v y)) :=
    gaussian_observation_density p hv
  rw [hheat,gibbs_eq_withDensity] at hEq
  obtain ⟨hF₁,hp⟩ := gaussian_density_contDiff_pos p hv
  have hf := hF₁.continuous
  have hg : Continuous (normalizedDensity V) := (Real.continuous_exp.comp hV.neg).div_const _
  have hAE := (withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
    hg.measurable.ennreal_ofReal.aemeasurable).1 hEq
  have hAE' : density p v =ᵐ[(volume : Measure E)] normalizedDensity V := by
    filter_upwards [hAE] with y hy
    have h := congrArg ENNReal.toReal hy
    rwa [ENNReal.toReal_ofReal (hp y).le,
      ENNReal.toReal_ofReal (density_positive hV hIV y).le] at h
  have hC := Measure.eq_of_ae_eq hAE' hf hg
  have hLog : (fun y => Real.log (density p v y)) =
      (fun y => -V y - Real.log (partition V)) := by
    funext y
    rw [hC,log_normalizedDensity hV hIV]
  unfold logDensityScore gradient
  rw [hLog,show (fun y => -V y - Real.log (partition V)) =
      fun y => (-V) y + -(Real.log (partition V)) by
    funext y; simp only [Pi.neg_apply,sub_eq_add_neg]]
  rw [fderiv_add_const,fderiv_neg,map_neg]

end
end ColdStartV13.KineticReferenceScore

#print axioms ColdStartV13.KineticReferenceScore.heat_gibbs_reference_score
