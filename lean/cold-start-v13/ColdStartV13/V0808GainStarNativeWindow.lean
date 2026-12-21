import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarHeightCast
import ColdStartV13.V0808GainStarFixedWindowPrice
import ColdStartV13.V0808GainStarSharpUpper
import ColdStartV13.V0808GainStarMarkReadback

/-! Native window with the exact sampled upper charge, same precision and same upper law as the two held marks. -/
namespace ColdStartV13.V0808GainStarNativeWindow
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitStackAuxiliaryTreeRestriction (select)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open VisitFiniteGaussianProjection (TameRatio)
open VisitComplementDensity (stdDensity)
open VisitNativeTraceRead (atom peek peek_atom)
open VisitNativeArrayBilinear (B G)
open VisitNativeBracketNormalization (fibreMap)
open VisitActualAngularMixed (Z correction)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitActualMatrixAdjoint (std)
open VisitNativeTranslatedReference (ref)
open VisitNativeAugmentedTest (intoN)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitMomentumRegression (absoluteGain physical_noise_lower)
open VisitCoefficientPhysicalPath (tangent full dot mass)
open VisitPositionMixedScore (momScore)
open VisitGeneralSideFrame (Frame Regular)
open VisitGeneralGainClock (time)
open VisitRetainedOUProjection (retainedLower)
open V0808InitialSideFrame (gain lower_gain)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open V0808GainUniformPhysicalTangent (test)
open V0808GainNativeTangents (compactPath db)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarHeldWitness (ψ₁ ψ₂)
open V0808GainStarPhysicalPay (diag)
open V0808GainStarCanonicalRows (rowPair)
open V0808StarCompactGainDerivative (signedRate)
open V0808PaidGainHessian (prior)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808GainConditionalHaar.SideObservation (observeKernel observeKernel_markov)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable rejoin_side_split)
open V0808GainPhysicalSplitHaar (retainedBase spareDensity)
open V0808GainPhysicalSplitMap (split split_cont)
open V0808GainNativeSplitOrigin (unitRaw)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (readBlock frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open V0808CanonicalOldLikelihood (canonical)
open RelativeDeBruijn (densityLaw)
open scoped ContDiff ENNReal BigOperators ProbabilityTheory MeasureTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "j" C:max => Fin.last (physicalCount (Data.p C) h+size (Data.p C) h)
local notation "r" => (1-(1/2:ℝ)^2)

open V0808GainStarSignedRead (value spare)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainUpperSideThinLog (sidePotential)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open ExponentialSquareMoment (HasMoment map_lipschitz)

open VisitGeneralMixedNormalize (price)
open V0808GainStarPairedMarkPrice (energy)
open V0808GainStarUpperPositionPrice (charge)
open V0808GainStarCovariance (covariance)
open V0808GainNativeWindowB2Charge (window)
open private upperGain from ColdStartV13.V0808GainStarUpperPair
open V0808GainUniformPhysicalTangent (uniform)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open V0808OldPositionFisher (potential)
open HeatTail (heatLaw)
open VisitMatrixEntropyEndpoints (dimension)
open V0808GainNativePairedWindow (Inputs markEnergy scoreEnergy)


set_option maxHeartbeats 1700000 in
/-- The only additional condition here is finiteness of the stated,
genuine sample bill. It is proved independently by terminal position,
sharp covariance/rough tail, and native B2 finiteness. -/
theorem universal :
    ∃ K : ℕ,∀ {h d : ℕ},∀ (C : Data d) (H : C.H=h+1) (E : State d (VisitStackAuxiliaryFullLabels.M C.p h)≃State d (VisitStackAuxiliaryFullLabels.M C.p h))
    (c : Fin (VisitStackAuxiliaryFullLabels.M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
      {s a v : ℝ}, s∈Icc (0:ℝ) (1/16) → 10≤a → v∈Icc (a+2) (a+3) →
    1≤(C.L:ℝ) → 0<dimension (Fin d) → Real.log (dimension (Fin d))≤(C.L:ℝ) → v≤100*(C.L:ℝ)+13 →
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let I := ENNReal.ofReal (canonicalFisher C.frame h ξ (potential C) (step+1) (pastLengths (step+1) hist))
    let ζ₀ : Reduction C.p C.H := H.symm ▸ ζ
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let Γ := fun p=>observed Λ ζθ s p H E
    let F := ∫⁻y,energy C E c ζ θ k s v y ∂Γ v
    let D := ∫⁻y,charge C H E c ζθ k s v y ∂Γ v
    let M := ∫⁻y,covariance C H E c ζθ k s v y ∂Γ v
    let W := ∫⁻y,window C H E ζ₀ θ k 1 s v y ∂Γ v
    let B := 4*(I+D)+2*M+W
    let T := fun p=>∫y,signedRate ζ s p θ E (k p) (prior C) r (lift c).adjoint y ∂Γ p
    B<⊤ →
    IntegrableOn T (Icc a (a+1)) ∧
      (∫p in Icc a (a+1),|T p|) ≤
        ((10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ))*
          √F.toReal*√(B.toReal+(2:ℝ)^(-4*(C.L:ℝ))) := by
  obtain ⟨K,hWin⟩ := V0808GainStarFixedWindowPrice.universal
  refine ⟨K,?_⟩
  intro h d C H E c hStar hist step ζ θ s a v hs ha hv hL hd hdL hvL ξ Λ ℓ P k I ζ₀ ζθ Γ F D M W B T hB
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  have hp : 10≤v := by linarith only [ha,hv.1]
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hζθ : uniform ζ₀ θ=ζθ := by
    exact V0808GainStarHeightCast.uniform_eq H ζ θ
  have hcast : (H ▸ ζθ : Reduction C.p (h+1))=scaledReduction ζ θ := by
    exact V0808GainStarHeightCast.round H (scaledReduction ζ θ)
  have hSharp := V0808GainStarSharpUpper.actual C H E c hStar hξ hist step ζ₀ θ hs
  rw [hζθ] at hSharp
  obtain ⟨f₁,ν,hUnit,_hF₁,hT₁,hν,hνP,hQ,hP⟩ := hSharp
  let : IsProbabilityMeasure ν := hνP
  let : IsMarkovKernel (canonicalSpare (Fin.last (physicalCount C.p h+size C.p h)) f₁) := hQ
  have hUnit' : (unitRaw (Λ.map Prod.swap) (physicalCoeffs (scaledReduction ζ θ) s)).map E=
      densityLaw (vol d (VisitStackAuxiliaryFullLabels.M C.p h)) f₁ := by simpa only [hcast] using hUnit
  have hn : ∀p,10≤p→
      let f := obs E (raw (k p) (column (scaledReduction ζ θ) s p))
      Γ p=densityLaw (vol d (VisitStackAuxiliaryFullLabels.M C.p h)) f ∧ TameRatio f 1 ∧
      (densityLaw (vol d (VisitStackAuxiliaryFullLabels.M C.p h)) f).map (split (Fin.last (physicalCount C.p h+size C.p h)))=
        ν ⊗ₘ observeKernel (canonicalSpare (Fin.last (physicalCount C.p h+size C.p h)) f₁)
          (absoluteGain (∑i,(physicalCoeffs (scaledReduction ζ θ) s i)^2) p) := by
    intro p hp f
    obtain ⟨hΓ,hT,hNative,_,_,_⟩ := hP p hp
    exact ⟨by simpa only [hcast] using hΓ,by simpa only [hcast] using hT,by simpa only [upperGain,hcast] using hNative⟩
  obtain ⟨_,_,_,hMap,hPay,_⟩ := hP v hp
  have mPay : (∫⁻w,V0808GainStarUpperPair.pairCost C H E c ζ₀ θ f₁ s v w
      ∂(Γ v).map (side ∘ split (Fin.last (physicalCount C.p h+size C.p h))))≤B := by
    rw [hMap]
    exact hPay
  have hR₀ := hWin (h:=h) (d:=d) C H E c hStar hist step ζ θ hs ha hv hL hd hdL hvL f₁ hT₁ ν
    hν hB hUnit' hn mPay
  have hMap₀ :
      let Z := retainedSwap ν
      letI := retainedSwap_prob ν
      let Q := sideSpareKernel (canonicalSpare (Fin.last (physicalCount C.p h+size C.p h)) f₁)
      letI := sideSpareKernel_markov (canonicalSpare (Fin.last (physicalCount C.p h+size C.p h)) f₁)
      (Γ v).map (side ∘ split (Fin.last (physicalCount C.p h+size C.p h)))=Z.fst ⊗ₘ
        (Z.condKernel ⊗ₖ observeKernel Q
          (absoluteGain (∑i,(physicalCoeffs (scaledReduction ζ θ) s i)^2) v)) := by
    simpa only [upperGain,hcast] using hMap
  have hR₁ := (V0808GainStarMarkReadback.actual C H E c hStar hist step ζ θ
    (a:=a) hs hp f₁ ν hMap₀).2
  rw [hR₁] at hR₀
  exact hR₀


theorem fixed :
    ∃ K : ℕ,∀ (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
      {s a v : ℝ}, s∈Icc (0:ℝ) (1/16) → 10≤a → v∈Icc (a+2) (a+3) →
    1≤(C.L:ℝ) → 0<dimension (Fin d) → Real.log (dimension (Fin d))≤(C.L:ℝ) → v≤100*(C.L:ℝ)+13 →
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let I := ENNReal.ofReal (canonicalFisher C.frame h ξ (potential C) (step+1) (pastLengths (step+1) hist))
    let ζ₀ : Reduction C.p C.H := H.symm ▸ ζ
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let Γ := fun p=>observed Λ ζθ s p H E
    let F := ∫⁻y,energy C E c ζ θ k s v y ∂Γ v
    let D := ∫⁻y,charge C H E c ζθ k s v y ∂Γ v
    let M := ∫⁻y,covariance C H E c ζθ k s v y ∂Γ v
    let W := ∫⁻y,window C H E ζ₀ θ k 1 s v y ∂Γ v
    let B := 4*(I+D)+2*M+W
    let T := fun p=>∫y,signedRate ζ s p θ E (k p) (prior C) r (lift c).adjoint y ∂Γ p
    B<⊤ →
    IntegrableOn T (Icc a (a+1)) ∧
      (∫p in Icc a (a+1),|T p|) ≤
        ((10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ))*
          √F.toReal*√(B.toReal+(2:ℝ)^(-4*(C.L:ℝ))) := by
  obtain ⟨K,hK⟩ := universal
  exact ⟨K,hK (h:=h) (d:=d)⟩

end
end ColdStartV13.V0808GainStarNativeWindow
#assert_standard_axioms ColdStartV13.V0808GainStarNativeWindow.fixed

#assert_standard_axioms ColdStartV13.V0808GainStarNativeWindow.universal
