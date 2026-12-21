import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarCanonicalRows
import ColdStartV13.V0808GainStarPairedMarkPrice
import ColdStartV13.V0808GainNativePairedWindow

/-! Read both upper marks back on their native physical law. -/
namespace ColdStartV13.V0808GainStarMarkReadback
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
open V0808GainStarPairedMarkPrice (energy)
open private diag geom from ColdStartV13.V0808GainStarHeldWitness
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

open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainUpperSideThinLog (sidePotential)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open ExponentialSquareMoment (HasMoment map_lipschitz)

open VisitGeneralMixedNormalize (price)
open VisitMatrixEntropyEndpoints (dimension)
open V0808GainNativePairedWindow (Inputs markEnergy scoreEnergy)


set_option maxHeartbeats 1500000 in
/-- Real mark cost of the two window frames equals the actual ambient
nonnegative integral. Both the map and the integrand are preserved. -/
theorem actual (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
    {s a v : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v)
    (f₁ : S C→ℝ) [IsMarkovKernel (canonicalSpare (j C) f₁)]
    (ν : Measure (S C)) [IsProbabilityMeasure ν] :
    let ζθ := scaledReduction ζ θ
    let m := ∑i,(physicalCoeffs ζθ s i)^2
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let Γ := observed Λ (H.symm ▸ ζθ : Reduction C.p C.H) s v H E
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    let Q := sideSpareKernel (canonicalSpare (j C) f₁)
    letI := sideSpareKernel_markov (canonicalSpare (j C) f₁)
    let hi := R.condKernel ⊗ₖ observeKernel Q (absoluteGain m v)
    let rows := rowPair C E c ζ θ s a v k f₁ ν
    Γ.map (side ∘ split (j C))=R.fst ⊗ₘ hi →
    let F := markEnergy R.fst hi (fun w=>(rows w).1)+
      markEnergy R.fst hi (fun w=>(rows w).2)
    ENNReal.ofReal F=(∫⁻y,energy C E c ζ θ k s v y ∂Γ) ∧
      F=(∫⁻y,energy C E c ζ θ k s v y ∂Γ).toReal := by
  intro ζθ m ξ Λ ℓ P k Γ R Q hi rows hMap F
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let : IsMarkovKernel Q := sideSpareKernel_markov (canonicalSpare (j C) f₁)
  let mapS := side ∘ split (d:=d) (j C)
  let g₁ := fun w : A C×Y=>‖ψ₁ C E c ζ θ (k v) s v w‖^2
  let g₂ := fun w : A C×Y=>‖ψ₂ C E c ζ θ (k v) s v w‖^2
  let g := fun w=>g₁ w+g₂ w
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  obtain ⟨hE,_,hI,hX,hSp,hShift⟩ := geom C H E c hStar
  obtain ⟨hC₁,hC₂,hM₁,hM₂,_,_⟩ := V0808GainStarHeldWitness.high C H E c hStar hξ hist step ζ θ hs hv
  obtain ⟨hk,hK,_⟩ := (V0808CanonicalOldLikelihood.actual C.frame h hξ hist step).2 v hv
  have hI₁ : Integrable g₁ (R.fst ⊗ₘ hi) := by
    have hi₁ := (memLp_two_iff_integrable_sq_norm hC₁.aestronglyMeasurable).1 hM₁
    rw [hMap] at hi₁
    exact hi₁
  have hI₂ : Integrable g₂ (R.fst ⊗ₘ hi) := by
    have hi₂ := (memLp_two_iff_integrable_sq_norm hC₂.aestronglyMeasurable).1 hM₂
    rw [hMap] at hi₂
    exact hi₂
  have hF : F=(∫ w,g w ∂R.fst ⊗ₘ hi) := by
    change (∫ w,g₁ w ∂R.fst ⊗ₘ hi)+(∫ w,g₂ w ∂R.fst ⊗ₘ hi)=_
    exact (integral_add hI₁ hI₂).symm
  have hN (w : A C×Y) : 0≤g w := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB : Measurable (fun w : A C×Y=>ENNReal.ofReal (g w)) :=
    ((hC₁.norm.pow 2).add (hC₂.norm.pow 2)).measurable.ennreal_ofReal
  have hR : 1-(∑i,(c i)^2)=r := by
    have hc : c=V0808GainStarPreshearPayoff.starCoeff C.p h := hStar.choose_spec.2.1
    calc
      1-(∑i,(c i)^2)=1-(∑i,(V0808GainStarPreshearPayoff.starCoeff C.p h i)^2) := by rw [hc]
      _ = r := congrArg (fun q : ℝ=>1-q) (V0808GainStarPreshearPayoff.mass C.p h)
  have hPt (y : S C) : g (mapS y)=(energy C E c ζ θ k s v y).toReal := by
    let w := mapS y
    have hy : fibreMap (j C) w.1 w.2=y := rejoin_side_split (j C) y
    obtain ⟨h₁,h₂,_⟩ := V0808GainStarHeldWitness.held C H E c hStar hE.smooth hI hX hSp hShift
      ζ θ (k v) hk hK hs hv w
    let b := compactPath (h:=h) v (uniformRetained ζ s) θ
    let t := db v (tangent (precisionGain v) (uniformRetained ζ s θ) (uniformDirection ζ s))
    let L := fun y=>Real.log (obs E (raw (k v) b) y/ref (prior C) r (lift c).adjoint y)
    let Z₁ := fun y=>G L y-lift b (Z (k v) b E y)
    let W := correction (k v) b t E
    let u := fun y=>(precisionGain v) • ((lift b).adjoint (W y)+(lift t).adjoint (Z₁ y))
    let v₂ := fun y=>(diag (h:=h) C).symm (Z₁ y)
    change ψ₁ C E c ζ θ (k v) s v w=u (fibreMap (j C) w.1 w.2) at h₁
    change ψ₂ C E c ζ θ (k v) s v w=v₂ (fibreMap (j C) w.1 w.2) at h₂
    change ‖ψ₁ C E c ζ θ (k v) s v w‖^2+‖ψ₂ C E c ζ θ (k v) s v w‖^2=_
    rw [h₁,h₂,hy]
    unfold energy
    rw [hR]
    exact (ENNReal.toReal_ofReal (add_nonneg (sq_nonneg ‖u y‖) (sq_nonneg ‖v₂ y‖))).symm
  have hPt' (y : S C) : ENNReal.ofReal (g (mapS y))=energy C E c ζ θ k s v y := by
    rw [hPt,ENNReal.ofReal_toReal]
    unfold energy
    exact ENNReal.ofReal_ne_top
  have hRead : ENNReal.ofReal F=(∫⁻y,energy C E c ζ θ k s v y ∂Γ) := calc
    _ = ∫⁻w,ENNReal.ofReal (g w) ∂R.fst ⊗ₘ hi := by
      rw [hF]
      have ig : Integrable g (R.fst ⊗ₘ hi) := hI₁.add hI₂
      exact ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ hN)
    _ = ∫⁻y,ENNReal.ofReal (g (mapS y)) ∂Γ := by
      rw [←hMap,lintegral_map hB (side_measurable.comp (split_cont (j C)).measurable)]
    _ = _ := lintegral_congr hPt'
  refine ⟨hRead,?_⟩
  have h := congrArg ENNReal.toReal hRead
  have nF : 0≤F := hF.symm ▸ integral_nonneg hN
  rw [ENNReal.toReal_ofReal nF] at h
  exact h

end
end ColdStartV13.V0808GainStarMarkReadback
#assert_standard_axioms ColdStartV13.V0808GainStarMarkReadback.actual
