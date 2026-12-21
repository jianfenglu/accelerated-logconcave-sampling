import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarCovariance

/-! Keep the exact normal old-curvature integral, without replacing it by the rough terminal cap. -/
namespace ColdStartV13.V0808GainStarSharpUpper
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitNativeTraceRead (atom peek peek_atom)
open ComparisonPhysicalDraws (readBlock frozenImpulse)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open V0808GainPhysicalSplitMap (split erase split_cont)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideReference (rejoin_side_split)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open V0808GainConditionalHaar.SideObservation (observeKernel observeKernel_markov)
open V0808GainUpperSideThinMap (fibreMap)
open V0808GainUpperSideThinLog (sidePotential conditionalLog)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarPreshearPayoff (starCoeff)
open V0808GainUniformPhysicalTangent (uniform test)
open V0808GainB2IntegratedGeometry (spare spare_sq_le)
open V0808GainB2WholeTable.Radius (physicalRadius bounds)
open V0808GainNativeWindowB2Charge (window fixedArray)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open VisitFiniteGaussianProjection (TameRatio)
open VisitPhysicalDiagonalMark (scale)
open VisitPositionAugmentedHessian (hNRoot)
open VisitPositionHessianRoot (hessianRoot)
open VisitNativeAugmentedTest (intoN tested_budget)
open VisitPositionMixedScore (posScore posScore_eq_gradient momScore)
open VisitRetainedPositionScore (upperPositionScore)
open VisitMomentumCurvatureContraction (weightedScore)
open VisitClockCurvatureInput (weighted_momScore_eq)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open VisitMomentumRegression (absoluteGain)
open VisitActualNativeMomentumEnergy (observedMark rawRead rawRead_meas)
open VisitActualPhaseMomentumL2 (score continuous_score phase_energy)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite (Joint)
open V0808CanonicalOldLikelihood (canonical)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitNativeTranslatedReference (ref)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonMomentStep (beforeNoiseLaw)
open HeatTail (heatLaw)
open HeatEndpoint (isProbabilityMeasure_heatLaw)
open V0808PaidGainHessian (prior root root_geometry)
open V0808OldPositionFisher (potential)
open V0808GainStarUpperPositionFull (upper)
open V0808GainStarUpperPositionPrice (charge)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open V0808GainStarCovariance (covariance)
open V0808GainStarUpperPair (pairCost)
open private rpos rle radius upperGain from ColdStartV13.V0808GainStarUpperPair
open scoped ENNReal ContDiff BigOperators MeasureTheory ProbabilityTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "R₀" => Real.sqrt (3/4:ℝ)

set_option maxHeartbeats 1500000 in
theorem actual (C : Data d) (H : C.H=h+1)
    (E : S C≃S C) (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1) {s : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let ζθ := uniform ζ θ
    let η := physicalCoeffs (H ▸ ζθ : Reduction C.p (h+1)) s
    let j := Fin.last (physicalCount C.p h+size C.p h)
    let FI := ENNReal.ofReal
      (canonicalFisher C.frame h ξ (potential C) (step+1) (pastLengths (step+1) history))
    ∃ (f₁ : S C→ℝ) (ν : Measure (S C)),
      (V0808GainNativeSplitOrigin.unitRaw (Λ.map Prod.swap) η).map E=
        RelativeDeBruijn.densityLaw (vol d (M C.p h)) f₁ ∧ ContDiff ℝ 2 f₁ ∧ TameRatio f₁ 1 ∧
      ν=(V0808GainPhysicalSplitHaar.retainedBase j).withDensity
        (V0808GainSameLawFibre.mass volume (V0808GainPhysicalSplitHaar.spareDensity j f₁)) ∧
      ∃ (hν : IsProbabilityMeasure ν)
        (hQ : IsMarkovKernel (canonicalSpare j f₁)),
      letI := hν
      letI := hQ
      let R := retainedSwap ν
      letI := retainedSwap_prob ν
      let Q := sideSpareKernel (canonicalSpare j f₁)
      letI := sideSpareKernel_markov (canonicalSpare j f₁)
      ∀p≥10,
        let β := upperGain C H ζθ s p
        let Γ := observed Λ ζθ s p H E
        let hi := R.fst ⊗ₘ (R.condKernel ⊗ₖ observeKernel Q β)
        let W := window C H E ζ θ k 1 s p
        let f := obs E (raw (k p) (column (H ▸ ζθ : Reduction C.p (h+1)) s p))
        Γ=RelativeDeBruijn.densityLaw (vol d (M C.p h)) f ∧ TameRatio f 1 ∧
        (RelativeDeBruijn.densityLaw (vol d (M C.p h)) f).map (split j)=
          ν ⊗ₘ observeKernel (canonicalSpare j f₁) β ∧
        Γ.map (side ∘ split j)=hi ∧
        (∫⁻w,pairCost C H E c ζ θ f₁ s p w ∂hi) ≤
          4*(FI+(∫⁻y,charge C H E c ζθ k s p y ∂Γ))+
          2*(∫⁻y,covariance C H E c ζθ k s p y ∂Γ)+(∫⁻y,W y ∂Γ) ∧
        (∫⁻y,covariance C H E c ζθ k s p y ∂Γ) ≤
          ENNReal.ofReal C.a*(ENNReal.ofReal (3*p)*Data.excess Λ (heatLaw (prior C) 1)) := by
  intro Λ ℓ P k ζθ η j FI
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let ρ := Λ.map Prod.swap
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let D := (lift (d:=d) c).adjoint
  have hc : c=starCoeff C.p h := hStar.choose_spec.2.1
  have hD (u : X) : D (atom j u).2=0 := by
    change (lift c).adjoint (atom j u).2=0
    rw [hc,V0808GainStarPreshearPayoff.adjoint,peek_atom,ite_eq_right (not_spare none),smul_zero]
  have hS : ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      (∀y,peek j (E y)=peek j y) ∧ (∀y u,E (y+atom j u)=E y+atom j u) := by
    obtain ⟨E₀,rfl,_,hF,hI,_⟩ := hStar
    obtain ⟨h₁,h₂,_,h₃,h₄⟩ := VisitTerminalFullArrayPack.actual E₀ hF hI
    exact ⟨h₁,h₂,h₃,h₄⟩
  have hE : PricedThird E ∧ Priced E.symm := by
    obtain ⟨E₀,rfl,_,_,_,hRows⟩ := hStar
    exact V0808GainEndpointPricedNative.actual C E₀
      (fun a b z=>⟨(hRows a b z).1,(hRows a b z).2.1,(hRows a b z).2.2.2⟩)
  let M₁ := V0808GainNativeSplitOrigin.Split.lawSource id η E ρ (stdGaussian (A C))
  let : IsProbabilityMeasure M₁ := V0808GainNativeSplitOrigin.Split.lawSource_prob
    id measurable_id η E hS.1.continuous ρ (stdGaussian (A C))
  obtain ⟨hm,hm',f₁,hUnit,hF₁,hT₁,hQ,hν,_hPrior,hFinite⟩ :=
    V0808GainNativeCanonicalSplit.actual C.frame h hξ history step C.p1 ζθ H hs E
      hS.1 hS.2.1 hE.1.price hE.2 hS.2.2.1 hS.2.2.2
  let ν := M₁.fst
  let : IsProbabilityMeasure ν := inferInstance
  have hQ₁ : IsMarkovKernel (canonicalSpare j f₁) := hQ
  let : IsMarkovKernel (canonicalSpare j f₁) := hQ₁
  refine ⟨f₁,ν,hUnit,hF₁,hT₁,hν,inferInstance,hQ₁,?_⟩
  intro R Q p hp β Γ hi W f
  let b := column (H ▸ ζθ : Reduction C.p (h+1)) s p
  let Z := fun y=>observedMark (k p) p b E y
  let S₂ := covariance C H E c ζθ k s p
  let U₂ := fun y=>ENNReal.ofReal (‖upper C H E c ζθ k s p y‖^2)
  obtain ⟨hΓ,hF,hT,hNative⟩ := hFinite p hp
  have hΓ' : Γ=RelativeDeBruijn.densityLaw (vol d (M C.p h)) f := hΓ
  have hNative' : (RelativeDeBruijn.densityLaw (vol d (M C.p h)) f).map (split j)=
      ν ⊗ₘ observeKernel (canonicalSpare j f₁) β := hNative
  have hSide : Γ.map (side ∘ split j)=hi := by
    calc
      _=(Γ.map (split j)).map side :=
        (Measure.map_map side_measurable (split_cont j).measurable).symm
      _=(ν ⊗ₘ observeKernel (canonicalSpare j f₁) β).map side :=
        congrArg (Measure.map side) ((congrArg (Measure.map (split j)) hΓ').trans hNative')
      _=hi := V0808GainConditionalHaar.SideObservation.side ν (canonicalSpare j f₁) β
  have hβsq : β^2<1 := by
    have h := (VisitSparePrecisionSpeed.spare_observation_bounds hm hm' hp).2.2.1
    change 1/(2*p)≤1-β^2 at h
    have hpos : 0<1/(2*p) := by positivity
    linarith only [h,hpos]
  have hβ : precisionGain p≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  obtain ⟨hk,hK,hLaw⟩ := (V0808CanonicalOldLikelihood.actual C.frame h hξ history step).2 p hp
  have hPt (y : S C) :
      pairCost C H E c ζ θ f₁ s p (side (split j y)) =
        2*U₂ y+2*S₂ y+W y := by
    let w := side (split j y)
    have ha : readBlock j w.1=0 := by
      change peek j (erase j y)=0
      unfold erase
      rw [map_sub,peek_atom,ite_eq_left rfl,sub_self]
    obtain ⟨hRead,hMom⟩ := V0808GainExactUpperSide.actual ν j f₁ hT₁ hν E hS.1 hS.2.1
      hS.2.2.1 hS.2.2.2 (k p) hk hK b hT hβsq hβ hNative (prior C)
      (sq_pos_of_pos rpos) D hD w.1 ha
    exact V0808GainStarCovariance.point C H E hS.1 hS.2.1 c hStar ζ θ f₁ k hs hp y hT hRead (hMom w.2)
  let T := fun y=>rawRead b (E.symm y)
  have hrTc : Continuous (rawRead (d:=d) b) :=
    continuous_fst.prodMk ((lift b).adjoint.continuous.comp continuous_snd)
  have hTc : Continuous T := hrTc.comp hS.2.1.continuous
  have hZ : Continuous Z := by
    change Continuous (fun y=>(InnerProductSpace.toDual ℝ X).symm (score (k p) p (T y)))
    exact (InnerProductSpace.toDual ℝ X).symm.continuous.comp ((continuous_score (k p) hk hK p).comp hTc)
  have hSM : Measurable S₂ := by
    have hm : Continuous (fun y : S C=>root C R₀ rpos (y.1+D y.2)) :=
      (root_geometry C rpos rle).1.comp (continuous_fst.add (D.continuous.comp continuous_snd))
    have hz : Continuous (fun y : S C=>spare C ζθ s p • Z y) :=
      hZ.const_smul (spare C ζθ s p)
    have hv : Continuous (fun y : S C=>root C R₀ rpos (y.1+D y.2) (spare C ζθ s p • Z y)) :=
      hm.clm_apply hz
    have hMeas : Measurable (fun y : S C=>
        ENNReal.ofReal (‖root C R₀ rpos (y.1+D y.2) (spare C ζθ s p • Z y)‖^2)) :=
      (hv.norm.pow 2).measurable.ennreal_ofReal
    exact hMeas
  have hCovCap : (∫⁻y,S₂ y ∂Γ)≤
      ENNReal.ofReal C.a*(ENNReal.ofReal (3*p)*Data.excess Λ (heatLaw (prior C) 1)) := by
    let ρ := spare C ζθ s p
    let V := fun y=>ENNReal.ofReal (‖Z y‖^2)
    have hVM : Measurable V := (hZ.norm.pow 2).measurable.ennreal_ofReal
    have hcv (y : S C) : S₂ y≤ENNReal.ofReal C.a*V y := by
      let R := root C R₀ rpos (y.1+D y.2)
      have hR : ‖R (ρ • Z y)‖ ≤ Real.sqrt C.a*‖ρ • Z y‖ :=
        (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((root_geometry C rpos rle).2.1 _) (norm_nonneg _))
      have hR₂ := pow_le_pow_left₀ (norm_nonneg _) hR 2
      rw [mul_pow,Real.sq_sqrt C.pars.1.le] at hR₂
      have hZ₂ : ‖ρ • Z y‖^2≤‖Z y‖^2 := by
        rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
        exact mul_le_of_le_one_left (sq_nonneg _) (spare_sq_le C ζθ s hp)
      change ENNReal.ofReal (‖R (ρ • Z y)‖^2)≤ENNReal.ofReal C.a*ENNReal.ofReal (‖Z y‖^2)
      rw [←ENNReal.ofReal_mul C.pars.1.le]
      exact ENNReal.ofReal_le_ofReal (hR₂.trans (mul_le_mul_of_nonneg_left hZ₂ C.pars.1.le))
    have hMap : Γ.map T=momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2)) :=
      V0808GainRawHighPosition.original_map C H Λ ζθ hs hp E hS.1.continuous hS.2.1.continuous
    let U := fun x : X×X=>ENNReal.ofReal (‖score (k p) p x‖^2)
    have hUM : Measurable U := ((continuous_score (k p) hk hK p).norm.pow 2).measurable.ennreal_ofReal
    have hV : V=U ∘ T := by
      funext y
      change ENNReal.ofReal (‖(InnerProductSpace.toDual ℝ X).symm (score (k p) p (T y))‖^2)=
        ENNReal.ofReal (‖score (k p) p (T y)‖^2)
      rw [LinearIsometryEquiv.norm_map]
    let ν₀ := heatLaw (prior C) 1
    let : IsProbabilityMeasure ν₀ := isProbabilityMeasure_heatLaw (prior C) 1
    have hpV : (∫⁻y,V y ∂Γ)≤ENNReal.ofReal (3*p)*Data.excess Λ ν₀ := by
      rw [hV,show ∫⁻y,(U ∘ T) y ∂Γ=∫⁻x,U x ∂Γ.map T from
        (lintegral_map hUM hTc.measurable).symm,hMap]
      exact phase_energy Λ ν₀ (V0808GainOldEntropy.actual C.frame h hξ history step (prior C))
        hp (k p) hk hK hLaw
    calc
      _≤∫⁻ y,ENNReal.ofReal C.a*V y ∂Γ := lintegral_mono hcv
      _=ENNReal.ofReal C.a*(∫⁻ y,V y ∂Γ) := lintegral_const_mul'' _ hVM.aemeasurable
      _≤_ := mul_le_mul' le_rfl hpV
  have hWM : Measurable W := by
    let v₀ := test (H ▸ ζ : Reduction C.p (h+1)) s
    have heq : W=V0808GainB2IntegratedGeometry.cost (VisitActualMatrixAdjoint.std (I:=Fin d))
        E (radius C) v₀ b (k p) 1 (spare C ζθ s p) p :=
      funext (V0808GainNativeWindowB2Charge.window_eq C H E hS.1 hS.2.1 hS.2.2.2 ζ θ k 1 s p)
    rw [heq]
    exact V0808GainB2IntegratedGeometry.measurable_cost _ E
      (hS.1.of_le (by norm_num)) (hS.2.1.of_le (by norm_num)) (radius C) v₀ b (k p) hk hK
      1 (spare C ζθ s p) p
  have hUPaid : (∫⁻y,U₂ y ∂Γ)≤2*(FI+(∫⁻y,charge C H E c ζθ k s p y ∂Γ)) :=
    V0808GainStarUpperPositionFull.actual C H E c hStar hξ history step ζθ hs hp
  refine ⟨hΓ',hT,hNative',hSide,?_,hCovCap⟩
  calc
    _ ≤ ∫⁻y,pairCost C H E c ζ θ f₁ s p (side (split j y)) ∂Γ := by
      rw [←hSide]
      exact lintegral_map_le _ (side_measurable.comp (split_cont j).measurable).aemeasurable
    _ ≤ ∫⁻y,2*U₂ y+2*S₂ y+W y ∂Γ := lintegral_mono (fun y=>(hPt y).le)
    _ = 2*(∫⁻y,U₂ y ∂Γ)+2*(∫⁻y,S₂ y ∂Γ)+(∫⁻y,W y ∂Γ) := by
      have hA : AEMeasurable (fun y=>2*S₂ y) Γ :=
        measurable_const.mul hSM |>.aemeasurable
      rw [lintegral_add_right' _ hWM.aemeasurable,lintegral_add_right' _ hA,
        lintegral_const_mul' 2 U₂ (by norm_num),
        lintegral_const_mul' 2 S₂ (by norm_num)]
    _ ≤ 2*(2*(FI+(∫⁻y,charge C H E c ζθ k s p y ∂Γ)))+
        2*(∫⁻y,S₂ y ∂Γ)+(∫⁻y,W y ∂Γ) :=
      add_le_add (add_le_add (mul_le_mul' le_rfl hUPaid) le_rfl) le_rfl
    _ = _ := by rw [←mul_assoc,show (2:ℝ≥0∞)*2=4 by norm_num]

end
end ColdStartV13.V0808GainStarSharpUpper
#assert_standard_axioms ColdStartV13.V0808GainStarSharpUpper.actual
