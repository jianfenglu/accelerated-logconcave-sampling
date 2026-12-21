import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.Reuse.TauCeti.ConditionalKL
import ColdStartV13.ModerateInitializationEntropy
import ColdStartV13.ModerateDecoderTransfer

/-! From the retained ideal terminal phase KL to its true unconditional
phase and position laws, and to the exact posterior readout. -/
namespace ColdStartV13.KineticTerminalMarginals
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.RandomLengthDisintegration ColdStartV13.KineticActualHistoryAveraging
open ColdStartV13.GaussianPosterior ColdStartV13.ModerateDecoderTransfer
open ColdStartV13.ModerateDecoderGaussian
open ColdStartV13.ModerateInitializationEntropy ColdStartV13.GibbsCurvature
open ColdStartV13.HeatTail ColdStartV13.TVTransfer ColdStartV13.TauCetiPort
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

def idealMixedPhase (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measure (Space d×Space d) := (actualJoint F n ξ j).snd

instance actualJoint_probability (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsProbabilityMeasure (actualJoint F n ξ j) := by
  rw [actualJoint_eq_compProd]
  infer_instance

instance idealMixedPhase_probability (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsProbabilityMeasure (idealMixedPhase F n ξ j) := by
  unfold idealMixedPhase
  infer_instance

theorem idealMixedPhase_eq_history_mix (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    idealMixedPhase F n ξ j = pastKernel F n ξ j ∘ₘ pastLaw j := by
  rw [idealMixedPhase,actualJoint_eq_compProd,Measure.snd_compProd]

theorem actual_joint_terminal_entropy_exact (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (ρ : Measure (Space d)) [IsProbabilityMeasure ρ] :
    klDiv (actualJoint F n ξ j) ((pastLaw j).prod (ρ.prod (stdGaussian (Space d)))) =
      ∫⁻ h, sourcePhaseEntropy F n ξ j ρ h ∂pastLaw j := by
  rw [actualJoint_eq_compProd,← Measure.compProd_const,klDiv_compProd_eq_add_lintegral,
    klDiv_self,zero_add]
  simp only [Kernel.const_apply,sourcePhaseEntropy]

theorem ideal_phase_KL_le_retained (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (ρ : Measure (Space d)) [IsProbabilityMeasure ρ] :
    klDiv (idealMixedPhase F n ξ j) (ρ.prod (stdGaussian (Space d))) ≤
      ∫⁻ h, sourcePhaseEntropy F n ξ j ρ h ∂pastLaw j := by
  let Q := (pastLaw j).prod (ρ.prod (stdGaussian (Space d)))
  have h := klDiv_map_le (actualJoint F n ξ j) Q measurable_snd
  change klDiv (idealMixedPhase F n ξ j)
    ((pastLaw j).prod (ρ.prod (stdGaussian (Space d)))).snd ≤
      klDiv (actualJoint F n ξ j) ((pastLaw j).prod (ρ.prod (stdGaussian (Space d)))) at h
  rw [Measure.snd_prod,actual_joint_terminal_entropy_exact] at h
  exact h

theorem ideal_terminal_KL_TV (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (ρ : Measure (Space d)) [IsProbabilityMeasure ρ]
    {e : ℝ} (he : 0 ≤ e)
    (hKL : (∫⁻ h, sourcePhaseEntropy F n ξ j ρ h ∂pastLaw j) ≤ ENNReal.ofReal (2*e)) :
    klDiv (idealMixedPhase F n ξ j) (ρ.prod (stdGaussian (Space d))) ≤ ENNReal.ofReal (2*e) ∧
      eventTV (idealMixedPhase F n ξ j) (ρ.prod (stdGaussian (Space d))) ≤ Real.sqrt e ∧
      eventTV (idealMixedPhase F n ξ j).fst ρ ≤ Real.sqrt e := by
  have hP := (ideal_phase_KL_le_retained F n ξ j ρ).trans hKL
  have hf := eventTV_le_sqrt_of_klDiv_le (show 0 ≤ 2*e by positivity) hP
  rw [show 2*e/2=e by ring] at hf
  have hg := eventTV_map_le Prod.fst measurable_fst (idealMixedPhase F n ξ j)
    (ρ.prod (stdGaussian (Space d)))
  change eventTV (idealMixedPhase F n ξ j).fst (ρ.prod (stdGaussian (Space d))).fst ≤ _ at hg
  rw [Measure.fst_prod] at hg
  exact ⟨hP,hf,hg.trans hf⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem idealDecoder_comp_eq_position (π : Measure E) [IsProbabilityMeasure π]
    (P : Measure (E×E)) [IsProbabilityMeasure P] :
    idealDecoder π ∘ₘ P = posteriorKernel π 1 ∘ₘ P.fst := by
  let : IsMarkovKernel (idealDecoder π) := idealDecoder_markov π
  let : IsMarkovKernel (posteriorKernel π (1:ℝ)) := posteriorKernel_markov π one_pos
  ext s hs
  rw [Measure.bind_apply hs (idealDecoder π).aemeasurable,
    Measure.bind_apply hs (posteriorKernel π 1).aemeasurable]
  unfold idealDecoder
  simp_rw [Kernel.comap_apply]
  rw [show P.fst = P.map Prod.fst from rfl,
    lintegral_map ((posteriorKernel π 1).measurable_coe hs) measurable_fst]

theorem ideal_terminal_posterior_TV (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (π : Measure (Space d)) [IsProbabilityMeasure π] (ρ : Measure (Space d))
    [IsProbabilityMeasure ρ] (hρ : heatLaw π 1 = ρ)
    {e : ℝ} (he : 0 ≤ e)
    (hKL : (∫⁻ h, sourcePhaseEntropy F n ξ j ρ h ∂pastLaw j) ≤ ENNReal.ofReal (2*e)) :
    klDiv (idealMixedPhase F n ξ j) (stationary π) ≤ ENNReal.ofReal (2*e) ∧
      eventTV (idealMixedPhase F n ξ j).fst (observation π) ≤ Real.sqrt e ∧
      eventTV (idealDecoder π ∘ₘ idealMixedPhase F n ξ j) π ≤ Real.sqrt e := by
  have hObs : observation π = ρ := (observation_eq_heat π).trans hρ
  have hStat : stationary π = ρ.prod (stdGaussian (Space d)) := by rw [stationary,hObs]
  obtain ⟨hP,hPV,hXV⟩ := ideal_terminal_KL_TV F n ξ j ρ he hKL
  let : IsProbabilityMeasure (stationary π) := stationary_probability π
  let : IsMarkovKernel (idealDecoder π) := idealDecoder_markov π
  have hD := eventTV_comp_le (idealDecoder π) (idealMixedPhase F n ξ j) (stationary π)
  rw [idealDecoder_recovers π,hStat] at hD
  rw [hStat,hObs]
  exact ⟨hP,hXV,hD.trans hPV⟩

end
end ColdStartV13.KineticTerminalMarginals

#print axioms ColdStartV13.KineticTerminalMarginals.ideal_terminal_posterior_TV

#assert_standard_axioms ColdStartV13.KineticTerminalMarginals.idealMixedPhase_eq_history_mix
#assert_standard_axioms ColdStartV13.KineticTerminalMarginals.ideal_terminal_posterior_TV
