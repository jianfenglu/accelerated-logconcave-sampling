import ColdStartV13.VisitGainTimeSideLogRead
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarHeightCast
import ColdStartV13.V0808GainStarBillBorel
import ColdStartV13.V0808GainStarHeldWitness
import ColdStartV13.V0808StarCompactGainRateBorel

/-! The literal whole-tree price families admit common jointly Borel versions on the original length and precision box. -/
namespace ColdStartV13.V0808GainStarPhysicalBills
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
open V0808GainUpperSideThinMap (fibreMap)
open VisitActualAngularMixed (Z correction)
open VisitActualNativeMomentumEnergy (observedMark rawRead)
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
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open V0808GainUniformPhysicalTangent (test)
open V0808GainNativeTangents (compactPath db)
open V0808GainEndpointStarMaterial (StarMaterial)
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

open V0808GainB2IntegratedGeometry (cost)
open V0808GainNativeWindowB2Charge (window)
open V0808GainStarUpperPositionPrice (charge)
open V0808GainStarPreshearPayoff (pos starCoeff)
open V0808GainStarPairedMarkPrice (energy)
open V0808GainStarCovariance (covariance)
open V0808PaidGainHessian (root root_geometry)
open V0808GainUniformPhysicalTangent (uniform)
open VisitGramGeometry (hsSq)
open GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open private diag geom from ColdStartV13.V0808GainStarHeldWitness
open private rpos rle from ColdStartV13.V0808GainStarUpperPair
open private raw_normalized from ColdStartV13.V0808GainNormalizedAngularMarks
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainUpperSideThinLog (sidePotential)
open VisitRetainedLikelihoodBridge (relativeJointLog)

open VisitGeneralMixedNormalize (price)
open VisitMatrixEntropyEndpoints (dimension)



local notation "T" => ℝ×ℝ
local notation "R₀" => Real.sqrt (3/4:ℝ)

/-- Both native columns have explicit Borel coordinates even at
off-domain lengths. Clamping only the precision avoids singular β. -/
private theorem columns (C : Data d) (ζ : Reduction C.p (h+1)) (θ : ℝ) :
    let p := fun q : T=>max 10 q.2
    let β := fun q=>precisionGain (p q)
    let b := fun q=>compactPath (h:=h) (p q) (uniformRetained ζ q.1) θ
    let t := fun q=>db (p q) (tangent (β q) (uniformRetained ζ q.1 θ) (uniformDirection ζ q.1))
    Measurable p ∧ Measurable β ∧ (∀i,Measurable (fun q=>b q i)) ∧
      (∀i,Measurable (fun q=>t q i)) ∧ (∀i,Measurable (fun q : T=>test ζ q.1 i)) := by
  intro p β b t
  have mp : Measurable p := measurable_const.max measurable_snd
  have mβ : Measurable β := by unfold β p precisionGain; fun_prop
  let a := fun q : T=>uniformRetained ζ q.1 θ
  let v := fun q : T=>uniformDirection ζ q.1
  have mv (i : Fin (Total C.p (h+1))) : Measurable (fun q : T=>v q i) := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact measurable_const
    · refine Fin.addCases (fun i=>?_) (fun i=>?_) i
      · simpa only [v,uniformDirection,Fin.cases_succ,Fin.addCases_left] using
          (measurable_fst.mul_const (ClockScheduledRetainedColumn.reduced C.p (h+1) ζ i))
      · simpa only [v,uniformDirection,Fin.cases_succ,Fin.addCases_right] using
          (show Measurable (fun _ : T=>(0:ℝ)) from measurable_const)
  have ma (i : Fin (Total C.p (h+1))) : Measurable (fun q : T=>a q i) := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact measurable_fst
    · exact (mv i.succ).const_mul θ
  have mMass : Measurable (fun q=>mass (a q)) :=
    Finset.measurable_sum _ (fun i _=>(ma i).pow_const 2)
  have mDot : Measurable (fun q=>dot (a q) (v q)) :=
    Finset.measurable_sum _ (fun i _=>(ma i).mul (mv i))
  let ρ := fun q=>Real.sqrt ((β q)^2-mass (a q))
  have mρ : Measurable ρ := ((mβ.pow_const 2).sub mMass).sqrt
  have mF (i : Fin (Total C.p (h+1)+1)) : Measurable (fun q=>full (β q) (a q) i) := by
    induction i using Fin.lastCases with
    | cast i => simpa only [full,Fin.lastCases_castSucc] using ma i
    | last =>
      simp only [full,Fin.lastCases_last]
      exact mρ
  have mG (i : Fin (Total C.p (h+1)+1)) :
      Measurable (fun q=>tangent (β q) (a q) (v q) i) := by
    induction i using Fin.lastCases with
    | cast i => simpa only [tangent,Fin.lastCases_castSucc] using mv i
    | last =>
      simp only [tangent,Fin.lastCases_last]
      exact mDot.neg.div mρ
  refine ⟨mp,mβ,fun i=>(mF (select i)).div mβ,fun i=>(mG (select i)).div mβ,?_⟩
  intro i
  induction i using Fin.lastCases with
  | cast i =>
    simpa only [test,Fin.snoc_castSucc,Function.comp_apply,
      V0808GainUniformPhysicalTangent.wideTest,uniformDirection,v] using
      (mv (VisitStackAuxiliaryColumnIdentity.bodyEmb (p:=C.p) (h:=h) i))
  | last =>
    simpa only [test,Fin.snoc_last] using (measurable_const : Measurable (fun _ : T=>(0:ℝ)))

set_option maxHeartbeats 2000000 in
/-- Four actual averages, with a Borel zero extension only outside
physical lengths. On the genuine length support these are not upper
envelopes or modified observations. -/
theorem borel (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) :
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let ζ₀ : Reduction C.p C.H := H.symm ▸ ζ
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let Γ := fun s p=>observed Λ ζθ s p H E
    ∃ F D M W : T→ℝ≥0∞, Measurable F ∧ Measurable D ∧ Measurable M ∧ Measurable W ∧
      ∀ q : T,q.1∈Icc (0:ℝ) (1/16) →
        let p := max 10 q.2
        F q=(∫⁻y,energy C E c ζ θ k q.1 p y ∂Γ q.1 p) ∧
        D q=(∫⁻y,charge C H E c ζθ k q.1 p y ∂Γ q.1 p) ∧
        M q=(∫⁻y,covariance C H E c ζθ k q.1 p y ∂Γ q.1 p) ∧
        W q=(∫⁻y,window C H E ζ₀ θ k 1 q.1 p y ∂Γ q.1 p) := by
  intro Λ ℓ P k ζ₀ ζθ Γ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  let p := fun q : T=>max 10 q.2
  let β := fun q=>precisionGain (p q)
  let b := fun q=>compactPath (h:=h) (p q) (uniformRetained ζ q.1) θ
  let t := fun q=>db (p q) (tangent (β q) (uniformRetained ζ q.1 θ) (uniformDirection ζ q.1))
  let v := fun q : T=>test ζ q.1
  let D := (lift (d:=d) c).adjoint
  let P₀ := prior C
  let J := smoothedPotential P₀ 1
  let R := (diag (h:=h) C).toContinuousLinearMap
  let Ri := (diag (h:=h) C).symm.toContinuousLinearMap
  let f := fun q y=>obs E (raw (k (p q)) (b q)) y
  let z := fun q y=>(β q)⁻¹ • Z (k (p q)) (b q) E y
  let L := fun q (y : S C)=>Real.log (f q y/ref P₀ r D y)
  let A₁ := fun q y=>G (L q) y-lift (b q) (Z (k (p q)) (b q) E y)
  let B₁ := fun q=>correction (k (p q)) (b q) (t q) E
  let u := fun q y=>β q • ((lift (b q)).adjoint (B₁ q y)+(lift (t q)).adjoint (A₁ q y))
  let δ := fun q y=>pos (L q) y-VisitTerminalRoughSelectedFisher.score (k (p q)) J
    (rawRead (b q) (E.symm y))
  let lam := fun q=>β q*b q (j C)
  let F₀ := fun q y=>ENNReal.ofReal (‖u q y‖^2+‖Ri (A₁ q y)‖^2)
  let D₀ := fun q y=>ENNReal.ofReal (‖δ q y‖^2)
  let M₀ := fun q (y : S C)=>ENNReal.ofReal
    (‖root C R₀ rpos (y.1+D y.2) (lam q • z q y)‖^2)
  let W₀ := fun q y=>ENNReal.ofReal
    ((lam q)^2*hsSq (std (I:=Fin d)) (V0808GainB2IntegratedGeometry.tangent E R (v q) y (z q y)))
  obtain ⟨hE,hIP,hI,_,_,hShift⟩ := geom C H E c hStar
  obtain ⟨mp,mβ,mb,mt,mv⟩ := columns C ζ (θ:ℝ)
  obtain ⟨hk,hLaw⟩ := V0808CanonicalOldLikelihood.actual C.frame h hξ hist step
  have hr : 0<r := by norm_num
  let : IsProbabilityMeasure P₀ := V0808PaidGainHessian.prior_probability C
  obtain ⟨mf,mz,mδ,mF⟩ := V0808GainStarBillBorel.ambient P₀ hr J
    (smoothedPotential_contDiff P₀ (by norm_num : 0<(1:ℝ))) D E hE.smooth hI Ri
    k hk (fun q hq=>⟨(hLaw q hq).1,(hLaw q hq).2.1⟩) p mp (fun _=>le_max_left _ _) β mβ b t mb mt
  have mD : Measurable D₀.uncurry := (mδ.norm.pow_const 2).ennreal_ofReal
  have mLam : Measurable lam := mβ.mul (mb (j C))
  have mM : Measurable M₀.uncurry := by
    have mInput : Measurable (fun w : T×S C=>w.2.1+D w.2.2) :=
      measurable_snd.fst.add (D.continuous.measurable.comp measurable_snd.snd)
    have mApply : Measurable (fun w : X×X=>root C R₀ rpos w.1 w.2) :=
      (((root_geometry C rpos rle).1.comp continuous_fst).clm_apply continuous_snd).measurable
    have mZ : Measurable (fun w : T×S C=>lam w.1 • z w.1 w.2) :=
      (mLam.comp measurable_fst).smul mz
    exact (((mApply.comp (mInput.prodMk mZ)).norm).pow_const 2).ennreal_ofReal
  have mT := V0808GainStarBillBorel.tangent E (hE.smooth.of_le (by norm_num))
    (hI.of_le (by norm_num)) R v mv z.uncurry mz
  have mW : Measurable W₀.uncurry := by
    unfold W₀ hsSq
    exact (((mLam.comp measurable_fst).pow_const 2).mul
      (Finset.measurable_sum _ (fun i _=>
        (((ContinuousLinearMap.apply ℝ (A C) (std (I:=Fin d) i)).continuous.measurable.comp
          mT).norm).pow_const 2))).ennreal_ofReal
  let μ := vol d (M C.p h)
  let : SFinite μ := by unfold μ vol; infer_instance
  let paid := fun (Z : T→S C→ℝ≥0∞) q=>∫⁻y,Z q y ∂densityLaw μ (f q)
  refine ⟨paid F₀,paid D₀,paid M₀,paid W₀,
    V0808GainStarBillBorel.integrated μ f F₀ mf mF,V0808GainStarBillBorel.integrated μ f D₀ mf mD,
    V0808GainStarBillBorel.integrated μ f M₀ mf mM,V0808GainStarBillBorel.integrated μ f W₀ mf mW,?_⟩
  intro q hs
  have hp : 10≤p q := le_max_left _ _
  have hb : b q=column (scaledReduction ζ θ) q.1 (p q) :=
    (V0808GainNativeTangents.auxiliary C.p1 ζ hs hp θ).2.1
  have hcast : (H ▸ ζθ : Reduction C.p (h+1))=scaledReduction ζ θ := by
    exact V0808GainStarHeightCast.round H (scaledReduction ζ θ)
  have hcast₀ : (H ▸ ζ₀ : Reduction C.p (h+1))=ζ := by
    exact V0808GainStarHeightCast.round H ζ
  have hζθ : uniform ζ₀ θ=ζθ := by
    exact V0808GainStarHeightCast.uniform_eq H ζ θ
  have hBeta : β q≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p q) (by linarith : 0<1+p q))).ne'
  have hz (y : S C) : z q y=observedMark (k (p q)) (p q) (b q) E y := by
    change (β q)⁻¹ • Z (k (p q)) (b q) E y=_
    rw [raw_normalized (k (p q)) (b q) E y (p q) hBeta,smul_smul]
    rw [inv_mul_cancel₀ hBeta,one_smul]
  have hLam : lam q=V0808GainB2IntegratedGeometry.spare C ζθ q.1 (p q) := by
    change precisionGain (p q)*b q (j C)=_
    rw [hb,←hcast,←hζθ]
    exact V0808GainNativeHighCostSplit.spare_eq C H ζ₀ θ hs hp
  obtain ⟨hΓ,_,hT⟩ := V0808GainNativeHaarOrigin.finite C.frame h hξ hist step C.p1 ζθ H hs hp
    E hE.smooth hI hE.price hIP
  have hΓ' : Γ q.1 (p q)=densityLaw μ (f q) := by
    change Γ q.1 (p q)=densityLaw μ (obs E (raw (k (p q)) (b q)))
    rw [hb,←hcast]
    exact hΓ
  have hT' : TameRatio (f q) 1 := by
    change TameRatio (obs E (raw (k (p q)) (b q))) 1
    rw [hb,←hcast]
    exact hT
  have hc : c=starCoeff C.p h := hStar.choose_spec.2.1
  have hFR : 1-(∑i,(c i)^2)=r := by
    rw [hc,V0808GainStarPreshearPayoff.mass]
  have hD (u : X) : D (atom (j C) u).2=0 := by
    change (lift c).adjoint (atom (j C) u).2=0
    rw [hc,V0808GainStarPreshearPayoff.adjoint (atom (j C) u),
      peek_atom,ite_eq_right (not_spare none),smul_zero]
  have h₁ (y : S C) : F₀ q y=energy C E c ζ θ k q.1 (p q) y := by
    simp only [energy,hFR]
    rfl
  have h₂ (y : S C) : D₀ q y=charge C H E c ζθ k q.1 (p q) y := by
    let w := side (split (j C) y)
    have ha : readBlock (j C) w.1=0 := by
      change peek (j C) (V0808GainPhysicalSplitMap.erase (j C) y)=0
      unfold V0808GainPhysicalSplitMap.erase
      rw [map_sub,peek_atom,ite_eq_left rfl,sub_self]
    have hY : fibreMap (j C) w.1 w.2=y := rejoin_side_split (j C) y
    have hPos := V0808GainStarUpperPositionPrice.position (g:=C.p) (h:=h) P₀ hr D (j C) hD
      w.1 ha (f q) hT' w.2
    rw [hY] at hPos
    unfold charge
    dsimp only
    rw [hFR,hcast,←hb]
    exact congrArg (fun x : X=>ENNReal.ofReal (‖x-VisitTerminalRoughSelectedFisher.score
      (k (p q)) J (rawRead (b q) (E.symm y))‖^2)) hPos.symm
  have h₃ (y : S C) : M₀ q y=covariance C H E c ζθ k q.1 (p q) y := by
    simp only [V0808GainStarCovariance.covariance,hcast,←hb,←hLam,←hz]
    rfl
  have h₄ (y : S C) : W₀ q y=window C H E ζ₀ θ k 1 q.1 (p q) y := by
    rw [V0808GainNativeWindowB2Charge.window_eq C H E hE.smooth hI hShift ζ₀ θ k]
    rw [hcast₀,hζθ,hcast,←hb,←hLam]
    simp only [W₀,cost,←hz,one_pow,one_mul]
    rfl
  have liftEq (U V : S C→ℝ≥0∞) (h : ∀y,U y=V y) :
      (∫⁻y,U y ∂densityLaw μ (f q))=∫⁻y,V y ∂Γ q.1 (p q) := by
    rw [hΓ']
    exact lintegral_congr h
  exact ⟨liftEq _ _ h₁,liftEq _ _ h₂,liftEq _ _ h₃,liftEq _ _ h₄⟩

end
end ColdStartV13.V0808GainStarPhysicalBills
#assert_standard_axioms ColdStartV13.V0808GainStarPhysicalBills.borel
