import ColdStartV13.VisitDriverMeasurable
import ColdStartV13.VisitFinalExecutableTV
import ColdStartV13.VisitScheduledLocalCertificate
import ColdStartV13.VisitScheduledKineticMoments

/-! Original-coordinate executable terminal TV with all deterministic Borel
validity discharged. Only the exact source entropy-drop and analytic local
physical and decoder certificates remain as premises. -/
namespace ColdStartV13.VisitBorelFinalTV
open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Real WithLp
open ColdStartV13.VisitScheduledActualOutput ColdStartV13.VisitScheduledLocalCertificate
open ColdStartV13.VisitScheduledKineticMoments ColdStartV13.VisitDriverReadout
open ColdStartV13.VisitDriverTape ColdStartV13.VisitDriverDecoderNoise
open ColdStartV13.VisitModerateRunBudget ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitIdealDriverStep
open ColdStartV13.ComparisonTableTree ColdStartV13.KineticActualHistoryAveraging
open ColdStartV13.KineticActualExtendedDrop ColdStartV13.KineticTerminalMarginals
open ColdStartV13.RandomLengthDisintegration ColdStartV13.KineticLengthHistoryLaw
open ColdStartV13.ComparisonEntropySchedule
open ColdStartV13.ModerateInitializationBudget ColdStartV13.ModerateDecoderTransfer
open ColdStartV13.ModerateInitializationEntropy
open ColdStartV13.ModerateDecoderGaussian ColdStartV13.KineticTerminalAffine
open ColdStartV13.V13OriginalNormalization ColdStartV13.GibbsCurvature
open ColdStartV13.HeatTail ColdStartV13.Precision ColdStartV13.TVTransfer
open scoped ENNReal NNReal ProbabilityTheory MeasureTheory
open ColdStartV13.VisitDriverMeasurable ColdStartV13.VisitFinalExecutableTV
noncomputable section

variable {d : ℕ} [Nontrivial (Space d)]

theorem executable_moderate_TV_of_edrop_and_analytic_fit
    {U : Space d→ℝ} (hU : Differentiable ℝ U) (xstar : Space d)
    {m₀ : ℝ} (hm₀ : 0<m₀) {L₀ : ℝ≥0}
    (hSC : StrongConvexOn univ m₀ U) (hLip : LipschitzWith L₀ (gradient U))
    (hMode : ∀ x, U xstar≤U x)
    {A cut : ℕ} {ε : ℝ} (hAB : 16*(cut+10)≤A) (hA : 262144≤A)
    (hε : 0<ε) (hε₁ : ε≤1/4) (hd : 1≤d)
    (hbranch : (L₀:ℝ)/m₀≤size d ε^cut)
    (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (hSM : ∀ j, Measurable (Hsharp j)) :
    let κ := (L₀:ℝ)/m₀
    let s := depthExponent A (size d ε)
    let K := 2^s
    let p := s*A
    let k := K/2-1
    let e := ε₀ A K
    let N := steps A K s κ
    let θ := ξ A K κ
    let W := scaledPotential (normalized U xstar L₀) (a A K)
    let V := J W
    let prior := gibbs W
    let g := fun x => (normalizedOracleRun xstar.ofLp (√(a A K/L₀))
      (originalGradientCoords U) x).value
    let T := implementedStep (p:=p) (q A K) (bits A K s) θ k g
    ∀ F : Frame p (q A K) (bits A K s) (Space d),
    let ν := idealMixedPhase F k θ
    (∀ i k₀, (∀ j : Fin i, k₀ j∈Ico (1/32:ℝ) (1/16)) →
      (sourceMomentumEntropy F k θ i (gibbs V) k₀+sourceRegularizer F k θ V (1/32) i k₀)/4≤
        Hsharp i k₀-sourcePositionEntropy F k θ i (gibbs V) k₀) →
    (∀ i k₀, (∀ j : Fin i, k₀ j∈Ico (1/32:ℝ) (1/16)) →
      Hsharp i k₀-sourcePositionEntropy F k θ i (gibbs V) k₀≤
        2*(sourceMomentumEntropy F k θ i (gibbs V) k₀+sourceRegularizer F k θ V (1/32) i k₀)) →
    (∀ hprior : IsProbabilityMeasure prior, ∀ j<N, ∀ᵐ k₀ ∂pastLaw j,
      (∫⁻ t, @preNoiseEntropy _ _ _ _ F k θ prior hprior j (k₀,t) ∂lengthScalarLaw)+
        ENNReal.ofReal (-signedSourceDropBudget F k θ e V Hsharp j k₀)≤
      (∫⁻ t, sourcePhaseEntropy F k θ (j+1) (gibbs V) (appendScalar j (k₀,t)) ∂lengthScalarLaw)+
        ENNReal.ofReal (signedSourceDropBudget F k θ e V Hsharp j k₀)) →
    (∀ j<N, ∀ᵐ w ∂ν j, Nonempty (ActualPhysicalCertificate
      (blockKernel (T j) w) (idealStep F k θ w) w e θ)) →
    (∀ hprior : IsProbabilityMeasure prior, ∀ᵐ w ∂stationary prior, Nonempty
      (ActualDecoderCertificate (p:=p) (q A K) e (bits A K s) K (K/2) k g hprior w.1)) →
    eventTV (actualOutput U xstar L₀ A ε κ) (gibbs U)≤ε := by
  intro κ s K p k e N θ W V prior g T F ν hLo hHi hExt hPhys hDec
  obtain ⟨hTM,hLeaf⟩ := scheduled_validity hLip xstar (show 3≤A by omega) ε κ
  exact executable_moderate_TV_of_local_fit_and_edrop hU xstar hm₀ hSC hLip hMode hAB hA hε hε₁ hd
    hbranch Hsharp hSM F hLo hHi hExt hTM hLeaf hPhys hDec

end
end ColdStartV13.VisitBorelFinalTV

#print axioms ColdStartV13.VisitBorelFinalTV.executable_moderate_TV_of_edrop_and_analytic_fit
