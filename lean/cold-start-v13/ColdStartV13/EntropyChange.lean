import ColdStartV13.EntropyJacobian
import ColdStartV13.HeatPosteriorUpper

/-! # Signed entropy change along a genuine differentiable map -/
namespace ColdStartV13.EntropyChange

open MeasureTheory InformationTheory ProbabilityTheory Set Filter InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatPosteriorUpper
open ColdStartV13.EntropyJacobian
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem real_gibbs_kl_eq {U W : E → ℝ} (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hUμ : Integrable U (gibbs U)) (hWμ : Integrable W (gibbs U)) :
    (klDiv (gibbs U) (gibbs W)).toReal =
      (∫ x, gibbsLogRatio U W x ∂gibbs U) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
  have hEq := gibbsLogRatio_ae U W hU hIU hIW
  have hi : Integrable (gibbsLogRatio U W) (gibbs U) :=
    (hWμ.sub hUμ).add (integrable_const _)
  have hAC : gibbs U ≪ gibbs W :=
    (tilted_absolutelyContinuous _ _).trans (absolutelyContinuous_tilted hIW)
  rw [toReal_klDiv hAC (hi.congr hEq.symm), integral_congr_ae hEq,probReal_univ,probReal_univ,
    add_sub_cancel_right]

/-- Exact entropy change across a differentiable measurable equivalence,
without requiring optimality or a forward entropy-loss assumption. -/
theorem gibbs_entropy_change {U V W : E → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hW : Continuous W)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hUμ : Integrable U (gibbs U)) (hVν : Integrable V (gibbs V))
    (hWμ : Integrable W (gibbs U)) (hWν : Integrable W (gibbs V))
    (T : E ≃ᵐ E) {T' : E → E →L[ℝ] E}
    (hDiff : ∀ x, HasFDerivAt T (T' x) x)
    (hmap : (gibbs U).map T = gibbs V) :
    Integrable (fun x => Real.log |(T' x).det|) (gibbs U) ∧
    (klDiv (gibbs V) (gibbs W)).toReal - (klDiv (gibbs U) (gibbs W)).toReal =
      ∫ x, W (T x)-W x-Real.log |(T' x).det| ∂gibbs U := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  have hVμ := (show Integrable V ((gibbs U).map T) by rwa [hmap]).comp_measurable T.measurable
  have hEq := log_normalized_densities_jacobian hU hV hIU hIV T hDiff hmap
  have hLog : Integrable (fun x => Real.log |(T' x).det|) (gibbs U) := by
    have hi : Integrable (fun x =>
        (-U x - Real.log (partition U)) - (-V (T x)-Real.log (partition V))) (gibbs U) :=
      (hUμ.neg.sub (integrable_const _)).sub (hVμ.neg.sub (integrable_const _))
    have he : (fun x => Real.log |(T' x).det|) =ᵐ[gibbs U] (fun x =>
        (-U x - Real.log (partition U)) - (-V (T x)-Real.log (partition V))) := hEq
    exact hi.congr he.symm
  refine ⟨hLog,?_⟩
  rw [real_gibbs_kl_eq hU hIU hIW hUμ hWμ,real_gibbs_kl_eq hV hIV hIW hVν hWν]
  have hVf : Continuous (gibbsLogRatio V W) := (hW.sub hV).add continuous_const
  have hVi : Integrable (gibbsLogRatio V W) (gibbs V) :=
    (hWν.sub hVν).add (integrable_const _)
  have heq := integral_map (μ:=gibbs U) T.measurable.aemeasurable
    (f:=gibbsLogRatio V W) hVf.aestronglyMeasurable
  rw [hmap] at heq
  rw [heq]
  have hiV := (show Integrable (gibbsLogRatio V W) ((gibbs U).map T) by
    rwa [hmap]).comp_measurable T.measurable
  have hiU : Integrable (gibbsLogRatio U W) (gibbs U) :=
    (hWμ.sub hUμ).add (integrable_const _)
  change Integrable (fun x => gibbsLogRatio V W (T x)) (gibbs U) at hiV
  rw [← integral_sub hiV hiU]
  apply integral_congr_ae
  filter_upwards [hEq] with x hx
  change gibbsLogRatio V W (T x)-gibbsLogRatio U W x = _
  rw [hx]
  unfold gibbsLogRatio
  ring

end
end ColdStartV13.EntropyChange
