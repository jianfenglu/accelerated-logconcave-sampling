import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarOriginalSignedWindow
import ColdStartV13.V0808GainStarHighSquares
import ColdStartV13.V0808GainStarPairedFourth
import ColdStartV13.V0808GainNativePairedWindow

/-! Native signed expectation after the common physical split. Both
payoffs have measurable ambient representatives on the exact lower
law. The expectation is still signed when the side is integrated. -/
namespace ColdStartV13.V0808GainStarFixedWindowPrice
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
open VisitMatrixEntropyEndpoints (dimension)
open V0808GainNativePairedWindow (Inputs markEnergy scoreEnergy)

set_option maxHeartbeats 1800000 in
/-- Quantitative bound for one exact physical precision window. The
only numerical input is the finite bill for the four original upper
score squares, not a premise on the signed payoff, lower source, or
time average. The fourth constant is constructed from the paid shear. -/
theorem universal :
    ∃ K : ℕ,∀ {h d : ℕ},∀ (C : Data d) (H : C.H=h+1) (E : (State d (M C.p h))≃(State d (M C.p h)))
    (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
      {s a v : ℝ}, s∈Icc (0:ℝ) (1/16) → 10≤a → v∈Icc (a+2) (a+3) →
    1≤(C.L:ℝ) → 0<dimension (Fin d) → Real.log (dimension (Fin d))≤(C.L:ℝ) → v≤100*(C.L:ℝ)+13 →
    ∀ (f₁ : (State d (M C.p h))→ℝ), TameRatio f₁ 1 →
    ∀ [IsMarkovKernel (canonicalSpare ((Fin.last (physicalCount C.p h+size C.p h))) f₁)] (ν : Measure ((State d (M C.p h)))) [IsProbabilityMeasure ν],
    ν=(retainedBase ((Fin.last (physicalCount C.p h+size C.p h)))).withDensity (V0808GainSameLawFibre.mass volume (spareDensity ((Fin.last (physicalCount C.p h+size C.p h))) f₁)) →
    ∀ {B : ℝ≥0∞}, B<⊤ →
    let ζorig : Reduction C.p C.H := H.symm ▸ ζ
    let ζθ := scaledReduction ζ θ
    let η := physicalCoeffs ζθ s
    let m := ∑i,(η i)^2
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let Γ := fun p=>observed Λ (H.symm ▸ ζθ : Reduction C.p C.H) s p H E
    let RS := retainedSwap ν
    letI := retainedSwap_prob ν
    let Q := sideSpareKernel (canonicalSpare ((Fin.last (physicalCount C.p h+size C.p h))) f₁)
    letI := sideSpareKernel_markov (canonicalSpare ((Fin.last (physicalCount C.p h+size C.p h))) f₁)
    let high := RS.condKernel ⊗ₖ observeKernel Q (absoluteGain m v)
    let rows := rowPair C E c ζ θ s a v k f₁ ν
    let T := fun p=>∫y,signedRate ζ s p θ E (k p) (prior C) r (lift c).adjoint y ∂Γ p
    let F := markEnergy RS.fst high (fun w=>(rows w).1)+markEnergy RS.fst high (fun w=>(rows w).2)
    (unitRaw (Λ.map Prod.swap) η).map E=densityLaw (vol d (M C.p h)) f₁ →
    (∀p,10≤p→
      let b := column ζθ s p
      let f := obs E (raw (k p) b)
      Γ p=densityLaw (vol d (M C.p h)) f ∧ TameRatio f 1 ∧
      (densityLaw (vol d (M C.p h)) f).map (split ((Fin.last (physicalCount C.p h+size C.p h))))=
        ν ⊗ₘ observeKernel (canonicalSpare ((Fin.last (physicalCount C.p h+size C.p h))) f₁) (absoluteGain m p)) →
    (∫⁻w,V0808GainStarUpperPair.pairCost C H E c ζorig θ f₁ s v w ∂(Γ v).map (side ∘ split ((Fin.last (physicalCount C.p h+size C.p h)))))≤B →
    IntegrableOn T (Icc a (a+1)) ∧
      (∫p in Icc a (a+1),|T p|) ≤
        ((10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ))*√F*√(B.toReal+(2:ℝ)^(-4*(C.L:ℝ))) := by
  obtain ⟨K,hFourth⟩ := V0808GainStarPairedFourth.universal
  refine ⟨K,?_⟩
  intro h d C H E c hStar hist step ζ θ s a v hs ha hv hL hd hdL hvL
    f₁ hf₁ hQ ν hνp hν B hB ζorig ζθ η m ξ Λ ℓ P k Γ RS Q high rows T F hUnit hFinite hPay
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  let : IsProbabilityMeasure RS := retainedSwap_prob ν
  let : IsMarkovKernel Q := sideSpareKernel_markov (canonicalSpare ((Fin.last (physicalCount C.p h+size C.p h))) f₁)
  let : IsMarkovKernel (observeKernel Q (absoluteGain m v)) :=
    observeKernel_markov Q (absoluteGain m v)
  let : IsMarkovKernel high := by unfold high; infer_instance
  let νS := RS.fst
  let D₁ := fun w=>(rows w).1
  let D₂ := fun w=>(rows w).2
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hChart : ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      (∀y,peek ((Fin.last (physicalCount C.p h+size C.p h))) (E y)=peek ((Fin.last (physicalCount C.p h+size C.p h))) y) ∧
      (∀y z,E (y+atom ((Fin.last (physicalCount C.p h+size C.p h))) z)=E y+atom ((Fin.last (physicalCount C.p h+size C.p h))) z) := by
    obtain ⟨E₀,rfl,_,hF,hI,_⟩ := hStar
    obtain ⟨h₁,h₂,_,h₃,h₄⟩ := VisitTerminalFullArrayPack.actual E₀ hF hI
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨hE,hI,hRead,hShift⟩ := hChart
  obtain ⟨p₁m,p₂m,hHigh,hReg,hSigned⟩ :=
    V0808GainStarOriginalSignedWindow.read C H E c hStar hist step ζ θ hs ha hv
      f₁ hf₁ ν hν hUnit hFinite
  obtain ⟨hMap,_,_⟩ := V0808GainStarCanonicalRows.actual C H E c hStar hist step ζ θ hs ha hv
    f₁ hf₁ ν hν hUnit hFinite
  have hHi : (Γ v).map (side ∘ split ((Fin.last (physicalCount C.p h+size C.p h))))=νS ⊗ₘ high := hMap v hv₀
  obtain ⟨_,hT,hNative⟩ := hFinite v hv₀
  obtain ⟨h4₁,h4₂,h4b₁,h4b₂⟩ := hFourth (h:=h) (d:=d) C H E c hStar hist step ζ θ (a:=a) hs hv₀ f₁ hf₁ ν hν hT hNative
  rw [hHi] at h4₁ h4₂ h4b₁ h4b₂
  have hPow : (2:ℝ)^(C.L*K)=2^((C.L:ℝ)*(K:ℝ)) := by rw [←Nat.cast_mul,Real.rpow_natCast]
  rw [hPow] at h4b₁ h4b₂
  have hOld := V0808CanonicalOldLikelihood.actual C.frame h hξ hist step
  obtain ⟨hPos₁,hPos₂,hCurv₁,hCurv₂,hBudget⟩ := V0808GainStarHighSquares.actual C H E c hStar hE hI hRead hShift
    ζ θ (a:=a) hs hv₀ k (hOld.2 v hv₀).1 (hOld.2 v hv₀).2.1 f₁ hf₁ ν hν (Γ v) hB hT hNative hPay
  rw [hHi] at hPos₁ hPos₂ hCurv₁ hCurv₂ hBudget
  obtain ⟨hC₁,hC₂,hM₁,hM₂,_,_⟩ := V0808GainStarHeldWitness.high C H E c hStar hξ hist step ζ θ hs hv₀
  change MemLp (ψ₁ C E c ζ θ (k v) s v) 2 ((Γ v).map (side ∘ split ((Fin.last (physicalCount C.p h+size C.p h))))) at hM₁
  change MemLp (ψ₂ C E c ζ θ (k v) s v) 2 ((Γ v).map (side ∘ split ((Fin.last (physicalCount C.p h+size C.p h))))) at hM₂
  rw [hHi] at hM₁ hM₂
  have hI₁ : Integrable (fun w : (ArraySpace (M C.p h) d)×(Space d×Space d)=>‖(D₁ w.1).ψ w.2‖^2) (νS ⊗ₘ high) :=
    (memLp_two_iff_integrable_sq_norm hC₁.aestronglyMeasurable).1 hM₁
  have hI₂ : Integrable (fun w : (ArraySpace (M C.p h) d)×(Space d×Space d)=>‖(D₂ w.1).ψ w.2‖^2) (νS ⊗ₘ high) :=
    (memLp_two_iff_integrable_sq_norm hC₂.aestronglyMeasurable).1 hM₂
  have hTime : Measurable (fun p=>time (gain m) v p) :=
    measurable_const.sub (Real.measurable_log.comp (by unfold gain absoluteGain VisitSparePrecisionSpeed.spareVariance; fun_prop))
  let P₁ := fun w : ((ArraySpace (M C.p h) d)×ℝ)×(Space d×Space d)=>
      (spare C ζ θ s w.1.2)^2*(value C E c ζ θ s k w.1.2 (fibreMap ((Fin.last (physicalCount C.p h+size C.p h))) w.1.1 w.2)).1
  let P₂ := fun w : ((ArraySpace (M C.p h) d)×ℝ)×(Space d×Space d)=>
      (spare C ζ θ s w.1.2)^2*(value C E c ζ θ s k w.1.2 (fibreMap ((Fin.last (physicalCount C.p h+size C.p h))) w.1.1 w.2)).2
  have in₁ : Inputs νS high D₁ P₁ a v K C.L :=
    ⟨fun w=>(hHigh w).1,hReg.mono (fun _ h=>h.1),hTime.comp measurable_snd,p₁m,
      hReg.mono (fun _ h p hp y=>(h.2.2 p hp y).1),
      hI₁,hPos₁,hCurv₁,h4₁,h4b₁⟩
  have in₂ : Inputs νS high D₂ P₂ a v K C.L :=
    ⟨fun w=>(hHigh w).2,hReg.mono (fun _ h=>h.2.1),hTime.comp measurable_snd,p₂m,
      hReg.mono (fun _ h p hp y=>(h.2.2 p hp y).2),
      hI₂,hPos₂,hCurv₂,h4₂,h4b₂⟩
  let b := fun p=>(spare C ζ θ s p)⁻¹^2
  have mb : Measurable b :=
    ((V0808GainStarSignedRead.borel C E c hE hI ζ θ s k hOld.1
      (fun p hp=>⟨(hOld.2 p hp).1,(hOld.2 p hp).2.1⟩)).2.inv).pow_const 2
  have hb : ∀p∈Icc a (a+1),0≤b p ∧ b p≤(10/9:ℝ) := by
    intro p hp
    have hp₀ := ha.trans hp.1
    refine ⟨sq_nonneg _,?_⟩
    change (precisionGain (max 10 p)*compactPath (h:=h) (max 10 p) (uniformRetained ζ s) θ ((Fin.last (physicalCount C.p h+size C.p h))))⁻¹^2≤_
    rw [max_eq_right hp₀]
    exact V0808GainPairedSignedTrace.compact_spare_scale C.p1 ζ hs hp₀ θ.2
  have hQ : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Icc a (a+1))),
      T p=b p*((∫ w,(D₁ w).E v p ∂νS)+1*(∫ w,(D₂ w).E v p ∂νS)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    simpa only [one_mul] using (hSigned p hp).2
  obtain ⟨hT₀,hT₁⟩ := V0808GainNativePairedWindow.paired νS high D₁ D₂
    ha hv (by positivity : 0≤(K:ℝ)) hL hd hdL hvL P₁ P₂ in₁ in₂ T b mb
    (by norm_num : 0≤(10/9:ℝ)) (zero_le_one : 0≤(1:ℝ)) hb hQ
  have he : scoreEnergy νS high D₁ v+scoreEnergy νS high D₂ v≤B.toReal := by
    change (∫w,(‖(D₁ w.1).pos v w.2‖^2+‖(D₁ w.1).weighted v w.2‖^2) ∂νS ⊗ₘ high)+
      (∫w,(‖(D₂ w.1).pos v w.2‖^2+‖(D₂ w.1).weighted v w.2‖^2) ∂νS ⊗ₘ high)≤_
    have hMerge := integral_add (hPos₁.add hCurv₁) (hPos₂.add hCurv₂)
    simp only [Pi.add_apply] at hMerge
    exact hMerge.ge.trans hBudget
  have hC : 0≤price K C.L (1/8) (1/2) := by
    unfold price VisitGeneralMixedNormalize.priceCore VisitGeneralSelectedBudget.cap
    positivity
  refine ⟨hT₀,hT₁.trans ?_⟩
  simp only [max_self, mul_one]
  change _ ≤ ((10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ))*
    √(markEnergy νS high D₁+markEnergy νS high D₂)*√(B.toReal+(2:ℝ)^(-4*(C.L:ℝ)))
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add he le_rfl))
  positivity


theorem actual :
    ∃ K : ℕ,∀ (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
      {s a v : ℝ}, s∈Icc (0:ℝ) (1/16) → 10≤a → v∈Icc (a+2) (a+3) →
    1≤(C.L:ℝ) → 0<dimension (Fin d) → Real.log (dimension (Fin d))≤(C.L:ℝ) → v≤100*(C.L:ℝ)+13 →
    ∀ (f₁ : S C→ℝ), TameRatio f₁ 1 →
    ∀ [IsMarkovKernel (canonicalSpare (j C) f₁)] (ν : Measure (S C)) [IsProbabilityMeasure ν],
    ν=(retainedBase (j C)).withDensity (V0808GainSameLawFibre.mass volume (spareDensity (j C) f₁)) →
    ∀ {B : ℝ≥0∞}, B<⊤ →
    let ζorig : Reduction C.p C.H := H.symm ▸ ζ
    let ζθ := scaledReduction ζ θ
    let η := physicalCoeffs ζθ s
    let m := ∑i,(η i)^2
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let Γ := fun p=>observed Λ (H.symm ▸ ζθ : Reduction C.p C.H) s p H E
    let RS := retainedSwap ν
    letI := retainedSwap_prob ν
    let Q := sideSpareKernel (canonicalSpare (j C) f₁)
    letI := sideSpareKernel_markov (canonicalSpare (j C) f₁)
    let high := RS.condKernel ⊗ₖ observeKernel Q (absoluteGain m v)
    let rows := rowPair C E c ζ θ s a v k f₁ ν
    let T := fun p=>∫y,signedRate ζ s p θ E (k p) (prior C) r (lift c).adjoint y ∂Γ p
    let F := markEnergy RS.fst high (fun w=>(rows w).1)+markEnergy RS.fst high (fun w=>(rows w).2)
    (unitRaw (Λ.map Prod.swap) η).map E=densityLaw (vol d (M C.p h)) f₁ →
    (∀p,10≤p→
      let b := column ζθ s p
      let f := obs E (raw (k p) b)
      Γ p=densityLaw (vol d (M C.p h)) f ∧ TameRatio f 1 ∧
      (densityLaw (vol d (M C.p h)) f).map (split (j C))=
        ν ⊗ₘ observeKernel (canonicalSpare (j C) f₁) (absoluteGain m p)) →
    (∫⁻w,V0808GainStarUpperPair.pairCost C H E c ζorig θ f₁ s v w ∂(Γ v).map (side ∘ split (j C)))≤B →
    IntegrableOn T (Icc a (a+1)) ∧
      (∫p in Icc a (a+1),|T p|) ≤
        ((10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ))*√F*√(B.toReal+(2:ℝ)^(-4*(C.L:ℝ))) := by
  obtain ⟨K,hK⟩ := universal
  exact ⟨K,hK (h:=h) (d:=d)⟩

end
end ColdStartV13.V0808GainStarFixedWindowPrice
#assert_standard_axioms ColdStartV13.V0808GainStarFixedWindowPrice.actual
#print axioms ColdStartV13.V0808GainStarFixedWindowPrice.actual

#assert_standard_axioms ColdStartV13.V0808GainStarFixedWindowPrice.universal
