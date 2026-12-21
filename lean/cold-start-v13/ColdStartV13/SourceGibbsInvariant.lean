import ColdStartV13.EntropyJacobian
import ColdStartV13.HeatPosteriorUpper
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The positional Fisher does not depend on the chosen normalized
smooth Gibbs representation of the same measure. -/
namespace ColdStartV13.SourceGibbsInvariant
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.EntropyJacobian ColdStartV13.HeatPosteriorUpper ColdStartV13.GibbsCurvature
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem source_gibbsFisher_invariant {U U' : E→ℝ} (hU : Continuous U) (hU' : Continuous U')
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hIU' : Integrable (fun x => Real.exp (-U' x)) volume)
    (hEq : gibbs U = gibbs U') (V : E→ℝ) (μ : Measure E) :
    gibbsFisher U V μ = gibbsFisher U' V μ := by
  have hf : Continuous (normalizedDensity U) := (Real.continuous_exp.comp hU.neg).div_const _
  have hg : Continuous (normalizedDensity U') := (Real.continuous_exp.comp hU'.neg).div_const _
  rw [gibbs_eq_withDensity,gibbs_eq_withDensity] at hEq
  have hAE := (withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
    hg.measurable.ennreal_ofReal.aemeasurable).1 hEq
  have hAE' : normalizedDensity U =ᵐ[(volume : Measure E)] normalizedDensity U' := by
    filter_upwards [hAE] with x hx
    have q := congrArg ENNReal.toReal hx
    rw [ENNReal.toReal_ofReal (density_positive hU hIU x).le,
      ENNReal.toReal_ofReal (density_positive hU' hIU' x).le] at q
    exact q
  have hPt := Measure.eq_of_ae_eq hAE' hf hg
  have hS : gibbsLogRatio U V = gibbsLogRatio U' V := by
    funext x
    have hL := congrArg Real.log (congrFun hPt x)
    rw [log_normalizedDensity hU hIU,log_normalizedDensity hU' hIU'] at hL
    unfold gibbsLogRatio
    linarith
  unfold gibbsFisher
  rw [hS]

end
end ColdStartV13.SourceGibbsInvariant
