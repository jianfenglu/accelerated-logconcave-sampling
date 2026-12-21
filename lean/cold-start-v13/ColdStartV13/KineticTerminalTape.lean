import ColdStartV13.KineticTerminalMarginals
import ColdStartV13.ComparisonPhaseMeasurable
import ColdStartV13.ComparisonMixedMoment

/-! Two concrete realizations of the same unconditional ideal phase:
the original independent length/Gaussian tape and the mixed current
parameter kernel. -/
namespace ColdStartV13.KineticTerminalTape
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.RandomLengthDisintegration ColdStartV13.PhysicalLengthReplay
open ColdStartV13.VisitOuterArithmetic ColdStartV13.KineticTerminalMarginals
open ColdStartV13.ComparisonPhaseMeasurable ColdStartV13.ComparisonMixedMoment
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

theorem idealMixedPhase_eq_tape (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    idealMixedPhase F n ξ j =
      (lengthPairTape.prod (noiseTape p n d)).map
        (fun z => phaseReplay F n ξ j (observedLengths z.1,z.2)) := by
  have hObs : Measurable observedLengths := by
    apply Measurable.of_eval
    intro i
    have hm : Measurable (fun z : ℝ×ℝ => sampleLength (1/16) z.1 z.2) := by
      unfold sampleLength
      fun_prop
    exact hm.comp (measurable_pi_apply i)
  have hm := (phaseReplay_measurable F n ξ j).comp ((hObs.comp measurable_fst).prodMk measurable_snd)
  let Y := fun z : (ℕ→ℝ×ℝ)×PhysicalTape p n d =>
    (pastLengths j z.1,phaseReplay F n ξ j (observedLengths z.1,z.2))
  have hY : Measurable Y := ((pastLengths_measurable j).comp measurable_fst).prodMk hm
  change ((lengthPairTape.prod (noiseTape p n d)).map Y).map Prod.snd =
      (lengthPairTape.prod (noiseTape p n d)).map _
  rw [Measure.map_map measurable_snd hY]
  rfl

theorem idealMixedPhase_succ_eq_parameter_mix
    (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    idealMixedPhase F n ξ (j+1) =
      parameterPhase F n ξ j ∘ₘ lengthParametersLaw j := by
  rw [idealMixedPhase_eq_history_mix]
  ext s hs
  rw [Measure.bind_apply hs (pastKernel F n ξ (j+1)).aemeasurable,
    Measure.bind_apply hs (parameterPhase F n ξ j).aemeasurable]
  unfold pastLaw lengthParametersLaw
  rw [lintegral_map ((pastKernel F n ξ (j+1)).measurable_coe hs) (pastLengths_measurable (j+1)),
    lintegral_map ((parameterPhase F n ξ j).measurable_coe hs) (lengthParameters_measurable j)]
  apply lintegral_congr
  intro h
  have hP := parameterPhase_apply_realized F n ξ j h
  change parameterPhase F n ξ j (lengthParameters j h) = _ at hP
  rw [pastKernel_eq_frozenPhase,hP]

end
end ColdStartV13.KineticTerminalTape

#print axioms ColdStartV13.KineticTerminalTape.idealMixedPhase_eq_tape
#print axioms ColdStartV13.KineticTerminalTape.idealMixedPhase_succ_eq_parameter_mix
