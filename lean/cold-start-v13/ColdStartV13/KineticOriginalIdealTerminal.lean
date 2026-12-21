import ColdStartV13.KineticModerateTerminal
import ColdStartV13.KineticScheduledIdealTV

/-! The exact classified ideal moderate output in original coordinates.
Only the source one-step proposition remains a hypothesis. No assertion
about comparison/implementation fit is made here. -/
namespace ColdStartV13.KineticOriginalIdealTerminal
open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.RandomLengthDisintegration ColdStartV13.KineticActualHistoryAveraging
open ColdStartV13.KineticActualExtendedDrop ColdStartV13.KineticLengthHistoryLaw
open ColdStartV13.KineticTerminalMarginals ColdStartV13.KineticTerminalAffine
open ColdStartV13.KineticScheduledIdealTV ColdStartV13.KineticModerateTerminal
open ColdStartV13.V13OriginalNormalization ColdStartV13.ModerateDecoderGaussian
open ColdStartV13.ModerateDecoderTransfer ColdStartV13.ModerateInitializationEntropy
open ColdStartV13.ComparisonEntropySchedule ColdStartV13.GibbsCurvature
open ColdStartV13.Precision ColdStartV13.TVTransfer
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

variable {p d : ℕ} {q L : ℝ} [Nontrivial (Space d)]

theorem original_ideal_terminal_of_extended_edrop
    (F : Frame p q L (Space d)) (n : ℕ)
    {U : Space d→ℝ} (hU : Differentiable ℝ U) (p₀ : Space d)
    {m₀ : ℝ} (hm₀ : 0 < m₀) {L₀ : NNReal}
    (hUsc : StrongConvexOn univ m₀ U) (hULip : LipschitzWith L₀ (gradient U))
    (hMode : ∀ x, U p₀ ≤ U x)
    {A cutoff : ℕ} {ε : ℝ}
    (hAB : 16*(cutoff+10) ≤ A) (hA : 262144 ≤ A)
    (hε : 0 < ε) (hε₁ : ε ≤ 1/4)
    (hbranch : (L₀:ℝ)/m₀ ≤ size d ε^cutoff)
    (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (hSM : ∀ j, Measurable (Hsharp j)) :
    let κ := (L₀:ℝ)/m₀
    let s := depthExponent A (size d ε)
    let K := 2^s
    let η := ε₀ A K
    let θ := ξ A K κ
    let N := steps A K s κ
    let W := scaledPotential (normalized U p₀ L₀) (a A K)
    let V := J W
    let π := gibbs W
    let P := idealMixedPhase F n θ N
    (∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) →
      (sourceMomentumEntropy F n θ i (gibbs V) k+sourceRegularizer F n θ V (1/32) i k)/4 ≤
        Hsharp i k-sourcePositionEntropy F n θ i (gibbs V) k) →
    (∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) →
      Hsharp i k-sourcePositionEntropy F n θ i (gibbs V) k ≤
        2*(sourceMomentumEntropy F n θ i (gibbs V) k+sourceRegularizer F n θ V (1/32) i k)) →
    (∀ hπ : IsProbabilityMeasure π, ∀ j<N, ∀ᵐ k ∂pastLaw j,
      (∫⁻ s, @preNoiseEntropy _ _ _ _ F n θ π hπ j (k,s) ∂lengthScalarLaw)+
        ENNReal.ofReal (-signedSourceDropBudget F n θ η V Hsharp j k) ≤
      (∫⁻ s, sourcePhaseEntropy F n θ (j+1) (gibbs V) (appendScalar j (k,s)) ∂lengthScalarLaw)+
        ENNReal.ofReal (signedSourceDropBudget F n θ η V Hsharp j k)) →
    ∀ hπ : IsProbabilityMeasure π,
      letI : IsProbabilityMeasure π := hπ
      klDiv P (stationary π) ≤ ENNReal.ofReal (2*η) ∧
      eventTV P.fst (observation π) ≤ Real.sqrt η ∧
      eventTV ((idealDecoder π ∘ₘ P).map (moderateAffine p₀ L₀ (a A K)))
        (gibbs U) ≤ ε := by
  intro κ s K η θ N W V π P hLo hHi hExt hπ
  let : IsProbabilityMeasure π := hπ
  have hCompare : m₀ ≤ L₀ := original_condition_ge_one hUsc hU hULip
  have hL₀ : 0 < (L₀:ℝ) := hm₀.trans_le hCompare
  have hκ : 1 ≤ κ := (le_div_iff₀ hm₀).2 (by simpa only [one_mul] using hCompare)
  have hNormalizedSC : StrongConvexOn univ κ⁻¹ (normalized U p₀ L₀) := by
    have hInv : κ⁻¹ = m₀/(L₀:ℝ) := inv_div _ _
    rw [hInv]
    exact normalized_strong hUsc hL₀ p₀
  have hNormMode : ∀ x, normalized U p₀ L₀ 0 ≤ normalized U p₀ L₀ x := by
    rw [normalized_zero]
    exact normalized_nonneg hMode L₀
  have hNormD := normalized_diff hU p₀ L₀
  have hNormLip := normalized_gradient_lip hU (by exact_mod_cast hL₀) hULip p₀
  have hIU : Integrable (fun x => Real.exp (-U x)) volume :=
    gibbs_integrable_of_mode hm₀ hUsc hU.continuous p₀ hMode
  have hKL := scheduled_terminal_KL_of_extended_edrop F n hNormD hAB hA hκ hbranch hε hε₁
    hNormalizedSC hNormLip (normalized_zero U p₀ L₀) hNormMode Hsharp hSM hLo hHi hExt
  have hTV := scheduled_ideal_marginals_from_KL F n hAB (le_trans zero_le_one hκ) hbranch hε
    hU.continuous hIU p₀ hL₀ hKL
  exact ⟨hTV.1,hTV.2.1,hTV.2.2.2.1.trans hTV.2.2.2.2⟩

end
end ColdStartV13.KineticOriginalIdealTerminal

#print axioms ColdStartV13.KineticOriginalIdealTerminal.original_ideal_terminal_of_extended_edrop
