import ColdStartV13.KineticTerminalMarginals
import ColdStartV13.KineticTerminalAffine

/-! The exact moderate schedule gives the requested accuracy for the
ideal posterior readout in original coordinates. The raw position
continues to have the Gaussian-smoothed target, not the posterior target. -/
namespace ColdStartV13.KineticScheduledIdealTV
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.RandomLengthDisintegration ColdStartV13.KineticActualHistoryAveraging
open ColdStartV13.KineticTerminalMarginals ColdStartV13.KineticTerminalAffine
open ColdStartV13.V13OriginalNormalization ColdStartV13.ModerateDecoderGaussian
open ColdStartV13.ModerateDecoderTransfer ColdStartV13.ModerateDecoderBlur
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail
open ColdStartV13.ModerateInitializationEntropy ColdStartV13.ModerateFinalBudget
open ColdStartV13.Precision ColdStartV13.TVTransfer
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

theorem scheduled_ideal_marginals_from_KL
    (F : Frame p q L (Space d)) (n : ℕ)
    {A cutoff : ℕ} {κ ε : ℝ}
    (hAB : 16*(cutoff+10) ≤ A) (hκ : 0 ≤ κ)
    (hκu : κ ≤ size d ε ^ cutoff) (hε : 0 < ε)
    {U : Space d→ℝ} (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (p₀ : Space d) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let η := ε₀ A K
    let θ := ξ A K κ
    let N := steps A K s κ
    let W := scaledPotential (normalized U p₀ L₀) (a A K)
    let V := J W
    let π := gibbs W
    letI : IsProbabilityMeasure π := gibbs_probability (scaled_normalized_integrable hU hIU p₀ hL₀
      (a_pos (Nat.one_le_pow s 2 (by decide))))
    let P := idealMixedPhase F n θ N
    (∫⁻ k, sourcePhaseEntropy F n θ N (gibbs V) k ∂pastLaw N) ≤ ENNReal.ofReal (2*η) →
    klDiv P (stationary π) ≤ ENNReal.ofReal (2*η) ∧
      eventTV P.fst (observation π) ≤ Real.sqrt η ∧
      eventTV (P.fst.map (moderateAffine p₀ L₀ (a A K)))
        (smooth (gibbs U) (scale L₀*Real.sqrt (a A K))) ≤ Real.sqrt η ∧
      eventTV ((idealDecoder π ∘ₘ P).map (moderateAffine p₀ L₀ (a A K))) (gibbs U) ≤ Real.sqrt η ∧
      Real.sqrt η ≤ ε := by
  intro s K η θ N W V π P hKL
  have hK : 1 ≤ K := Nat.one_le_pow s 2 (by decide)
  have hapos : 0 < a A K := a_pos hK
  have hW : Integrable (fun x => Real.exp (-W x)) volume :=
    scaled_normalized_integrable hU hIU p₀ hL₀ hapos
  let : IsProbabilityMeasure π := gibbs_probability hW
  have hTarget : heatLaw π 1 = gibbs V := (heat_potential_density hW).2.2
  let : IsProbabilityMeasure (gibbs V) :=
    hTarget ▸ ColdStartV13.HeatEndpoint.isProbabilityMeasure_heatLaw π 1
  let : IsProbabilityMeasure (observation π) := smooth_probability π 1
  let : IsMarkovKernel (idealDecoder π) := idealDecoder_markov π
  have he : 0 < η := ε₀_pos hK
  have hs := ideal_terminal_posterior_TV F n θ N π (gibbs V) hTarget he.le hKL
  have hRaw := eventTV_map_le (moderateAffine p₀ L₀ (a A K))
    (affine_continuous p₀ (L₀/(a A K))).measurable P.fst (observation π)
  have hObs : (observation π).map (moderateAffine p₀ L₀ (a A K)) =
      smooth (gibbs U) (scale L₀*Real.sqrt (a A K)) :=
      observed_target_moderate_unscale hU hIU p₀ hL₀ hapos
  rw [hObs] at hRaw
  have hDec := eventTV_moderate_unscale_eq hU hIU p₀ hL₀ hapos (idealDecoder π ∘ₘ P)
  obtain ⟨_,hfit,hfour,_,_,_,_⟩ := selected_small_growth hAB hκ hκu
  have hε' : Real.sqrt η ≤ ε := by
    simpa only [one_mul] using
      chosen_epsilon_compensates (A:=A) (K:=K) (d:=d) (j:=0) (C:=1) hε hK hfour hfit
        (by omega) (by norm_num) (by norm_num)
  exact ⟨hs.1,hs.2.1,hRaw.trans hs.2.1,hDec.le.trans hs.2.2,hε'⟩

end
end ColdStartV13.KineticScheduledIdealTV

#print axioms ColdStartV13.KineticScheduledIdealTV.scheduled_ideal_marginals_from_KL
