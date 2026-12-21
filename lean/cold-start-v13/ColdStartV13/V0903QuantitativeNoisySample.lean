import ColdStartV13.V0903QuantitativeNoisySource
import ColdStartV13.V0903QuantitativeNoisyAverage
import ColdStartV13.V0903QuantitativeOriginalRow
import ColdStartV13.VisitTerminalOriginalNoisyEndpointStatement

/-! Convert the native noisy interpolation bound (before the final refresh)
to the exact signed C_(1/p) and C_0 on the same old analytic array.
Its K cost is the genuine Borel table row, not a separately chosen
norm bound. This bridge is at each sampled length. -/
namespace ColdStartV13.V0903QuantitativeNoisySample
open Set Real MeasureTheory ProbabilityTheory InformationTheory WithLp InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead
open VisitReducedInitialRow VisitReducedArrayGainGeometry VisitActualMixedGainTape
open VisitTerminalUnitTaggedDensity VisitActualTraceSlots VisitController
open ClockScheduledRetainedColumn (Reduction)
open ClockScheduledHstarPrice (Data)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open VisitStackAuxiliaryCompactColumn (reduceAt reduceAt_mem)
open VisitStackAuxiliaryFullLabels (M paths paths_inj)
open VisitOuterArithmetic (sampleLength)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSubarrayCoordinates (spareCompletion)
open VisitSparePhysical (observedColumn precisionGain)
open VisitTerminalActualUpperLaw (pack)
open VisitTerminalCalibratedDirect (lo hi)
open VisitTerminalPaddedFrame (rho)
open VisitTerminalComplementLift (vec)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitEdropNativeImpulseMap (chartMap)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (wide take measurable_take)
open VisitActualNativeMomentumEnergy (observedMark)
open ExponentialSquareMoment
open RelativeDeBruijn (densityLaw)
open GibbsCurvature HeatTail GaussianConvolution
open VisitTerminalBetaPhysicalKeepRead (after)
open VisitTerminalPaddedFrame (act ldir)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalTrueCurvaturePrice (upper marked)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed wide_integral)
open VisitPositionHessianRoot (hessianRoot hessianRoot_continuous)
open VisitTerminalActualUpperLaw (equiv unpack)
open VisitRetainedArrayBayes (sourceRetainedJoint)
open VisitCoefficientSourceBochner (axis)
open VisitCoefficientPhysicalPath (full retained)
open VisitTerminalCalibratedDirect (lo)
open OuterTableColumns (bracketMeasure)
open VisitPrecisionAverage (average endPoint)
open scoped MeasureTheory ContDiff ENNReal
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

private def physicalPair {m d : ℕ} (μ : Measure (State d (m+1)))
    (η : Fin m→ℝ) (i : Fin m) (U Z₀ F₀ : State d (m+1)→Space d) (h p : ℝ) : ℝ :=
  let X := Space d
  let P := (μ.prod (stdGaussian X)).prod (stdGaussian X)
  let O := fun t : VisitTerminalFrozenSide.Z m d × X =>
    (VisitTerminalFrozenSide.side (VisitTerminalPaddedFrame.ncol η i) t.1,
      VisitTerminalMarkedBayes.center (VisitTerminalRankLift.gain p) h
        (VisitTerminalFrozenSide.pair (d:=d) (act η) (ldir η) t.1) +
      sqrt (VisitTerminalRowLikelihood.var (VisitTerminalRankLift.gain p) ((rho η)⁻¹^2) p h) • t.2)
  let u := fun t : VisitTerminalFrozenSide.Z m d × X=>U t.1.1
  let z := fun t : VisitTerminalFrozenSide.Z m d × X=>Z₀ t.1.1
  let F := fun t : VisitTerminalFrozenSide.Z m d × X=>F₀ t.1.1
  ∫t,inner ℝ (P[u|MeasurableSpace.comap O inferInstance] t)
    (P[z|MeasurableSpace.comap O inferInstance] t+(1+h) • P[F|MeasurableSpace.comap O inferInstance] t) ∂P

/-- The calibrated signed row with a stable head before instantiating the sampled chart. -/
private def signedPhysicalPair {m d : ℕ} (μ : Measure (State d (m+1)))
    (η : Fin m→ℝ) (i : Fin m) (U Z₀ F₀ : State d (m+1)→Space d) (h p : ℝ) : ℝ :=
  let γ := stdGaussian (Space d)
  let P := (μ.prod γ).prod γ
  let l := lo (fun t : State d (m+1)=>t.1) (fun t j=>peek j.castSucc t) (peek (Fin.last m)) η i h p
  V0903QuantitativeSignedRead.signed P l (fun t=>U t.1.1)
    (fun t=>Z₀ t.1.1+(1+h) • F₀ t.1.1)

/-- The real signed difference of the two original noisy precision endpoints.  The
length wrapper uses this name rather than unfolding the full charted conditional bracket. -/
def signedGap {m d : ℕ} (L : ℝ) (μ : Measure (State d (m+1)))
    (f : State d (m+1)→ℝ) (J : Space d→ℝ) (η : Fin m→ℝ) (i : Fin m) : ℝ :=
  let U := position f J
  let Z₀ := momentum f (ldir η)
  let F₀ := momentum f (act η-ldir η)
  let sub := signedPhysicalPair μ η i U Z₀ F₀
  average L (fun p=>|sub (1/p) p-sub 0 p|)

private def upperPhysical {m d : ℕ} (μ : Measure (State d (m+1)))
    (η : Fin m→ℝ) (G : State d (m+1)→Space d) (p : ℝ) : ℝ :=
  upper μ (fun t : State d (m+1)=>t.1) (fun t j=>peek j.castSucc t) (peek (Fin.last m)) G η p

private def endpointAllowance (L I K : ℝ) : ℝ := (2:ℝ)^(-4*L)*(1+I+K)

private def priceFactor (L B : ℝ) : ℝ :=
  exp 2+2*((2*(4*VisitGeneralMixedNormalize.price B L (1/8) (1/2))*exp 3)*(exp 2+1))

private theorem physicalPair_signed {m d : ℕ} (μ : Measure (State d (m+1)))
    [IsProbabilityMeasure μ] (η : Fin m→ℝ) (i : Fin m) (U Z₀ F₀ : State d (m+1)→Space d)
    (iZ : MemLp Z₀ 2 μ) (iF : MemLp F₀ 2 μ) (h p : ℝ) :
    physicalPair μ η i U Z₀ F₀ h p=signedPhysicalPair μ η i U Z₀ F₀ h p := by
  have row := V0903QuantitativeOriginalRow.actual (m:=m) (d:=d) μ η i h p U Z₀ F₀ iZ iF
  exact row

set_option maxHeartbeats 650000 in
private theorem bound_signed {m d : ℕ} (D : Data d) (μ : Measure (State d (m+1)))
    [IsProbabilityMeasure μ] (f : State d (m+1)→ℝ) (η : Fin m→ℝ) (i : Fin m)
    (J : Space d→ℝ) (dJ : ContDiff ℝ 4 J) (B I K : ℝ)
    (iZ : MemLp (momentum f (ldir η)) 2 μ) (iF : MemLp (momentum f (act η-ldir η)) 2 μ)
    (hBound : VisitTerminalOriginalNoisyEndpointStatement.Bound D μ f η i B I K J dJ) :
    let U := position f J
    let Z₀ := momentum f (ldir η)
    let F₀ := momentum f (act η-ldir η)
    let L := signedPhysicalPair μ η i U Z₀ F₀
    let HZ := marked (fun t : State d (m+1)=>t.1) (hessianRoot J (dJ.of_le (by norm_num))) Z₀
    let j := average D.L (fun p=>upperPhysical μ η U p+upperPhysical μ η F₀ p)
    let k := average D.L (upperPhysical μ η HZ)
    let e := endpointAllowance D.L I K
    let b := priceFactor D.L B
    average D.L (fun p=>|L (1/p) p-L 0 p|)≤b*((j+e)+sqrt ((j+e)*(k+e))) := by
  intro U Z₀ F₀ L HZ j k e b
  have same (h p : ℝ) : physicalPair μ η i U Z₀ F₀ h p=L h p :=
    physicalPair_signed μ η i U Z₀ F₀ iZ iF h p
  unfold VisitTerminalOriginalNoisyEndpointStatement.Bound at hBound
  change average D.L (fun p=>|physicalPair μ η i U Z₀ F₀ (1/p) p-physicalPair μ η i U Z₀ F₀ 0 p|)≤
    b*((j+e)+sqrt ((j+e)*(k+e))) at hBound
  simpa only [same] using hBound

set_option maxHeartbeats 1000000 in
theorem actual_signedGap {d : ℕ} (D:Data d) (hd:0<d) (H:D.H=(D.H-1)+1)
    (C₀ C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec:⇑C=chartMap D.frame 0 0)
    (es:⇑C=shearAmbient (p:=D.p) (h:=D.H-1) (1/2) ∘ ⇑C₀)
    (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p D.H)
    (i:Fin (physicalCount D.p (D.H-1)+Wn D.p (D.H-1)))
    (k:ℝ→Joint (Space d)→ℝ)(v:ℝ→Fin (M D.p (D.H-1))→ℝ)(u:D.ClockChoice) :
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let X:=Space d
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let _prior':=heatLaw prior (r^2)
    let J:=smoothedPotential prior r
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
    let m:=physicalCount D.p h+Wn D.p h
    let s:=sampleLength (1/16) g₁ g₂
    let ζh:Reduction D.p (h+1):=H ▸ ζ
    let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η:Fin m→ℝ:=fun j=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) R (j.cast e.symm)
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R)).map C

    let _γ:=stdGaussian X
    let y:=fun z:State d (m+1)=>z.1
    let b₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let x:=peek (d:=d) (Fin.last m)
    let _high:=upper μ y b₀ x

    (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (toLp 2)=
        densityLaw (stdGaussian (Joint X)) (k p)) →
    ∀(f:State d (m+1)→ℝ),Continuous f→(∀z,0<f z)→μ=densityLaw (vol d (m+1)) f→
    ∀(dJ:ContDiff ℝ 4 J)(B I K:ℝ),0≤I→0≤K→
    VisitTerminalOriginalNoisyEndpointStatement.Bound D μ f η i B I K J dJ →
    let Ω:=fun p=>V0903QuantitativeOmega.native D H Λ ζ C₀ C J (k p) s p (v p)
    let eStar:=(2:ℝ)^(-4*(D.L:ℝ))*(1+I+K)
    let row:=D.Z V0903QuantitativeCurvature.time.2 u Λ ζ none s
    let b:=exp 2+2*((2*(4*VisitGeneralMixedNormalize.price B D.L (1/8) (1/2))*exp 3)*(exp 2+1))
    ∃j:ℝ,0≤j ∧ ENNReal.ofReal j≤(∫⁻p,Ω p ∂bracketMeasure D.L)+ENNReal.ofReal eStar ∧
      signedGap D.L μ f J η i≤ b*(j+sqrt (j*(row.toReal+eStar))):=by
  intro h ξ X prior r prior' J Λ _ m s ζh e R η μ γ y body x high hk f cf pf lf dJ B I K nI nK
    hBound Ω eStar row b
  let U := position f J
  let Z₀ := momentum f (ldir η)
  let F₀ := momentum f (act η-ldir η)
  let : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  obtain ⟨_,allOld⟩:=VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨_,_,C',⟨E,eC,_⟩,_,_,_,_,_,reads,old⟩:=allOld D
  have eqC:C=C':=Equiv.ext (fun t=>congrFun (ec.trans
    (V0903SelectedChart.actual D.frame D.p1 0 0 C' E eC (reads 0 0)).symm) t)
  rw [←eqC] at old
  obtain ⟨oldP,oldM,f',lf',df',pf',_,_,hfour⟩:=old hist step time g₁ g₂ ζh
  let : IsProbabilityMeasure μ:=oldP
  let : (vol d (m+1)).IsAddHaarMeasure:=by unfold vol;infer_instance
  have ef:f'=f:=VisitTerminalSameDensityTame.same _ f' f df'.continuous cf
    (fun z=>(pf' z).le) (fun z=>(pf z).le) (lf'.symm.trans lf)
  subst f'
  have hr:0<r:=by dsimp [r];norm_num
  have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  obtain ⟨_,_,_,_,_,lj,psd,bH⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  obtain ⟨rel,_,_,cu,iu⟩:=VisitTerminalOriginalPhaseVectors.actual μ oldM f (df'.of_le (by simp)) pf
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfour) J lj
  let Hess:=hessianRoot J (dJ.of_le (by norm_num))
  let HZ:=marked y Hess Z₀
  let Kp:=fun p=>∫⁻z,let a:VisitInitialEntropyProductParams.Param d:=((s,z),p)
        ∫⁻w,V0903QuantitativeCurvature.squared D H C (dJ.of_le (by norm_num)) (k (max 10 p)) ζ s (max 10 p) z w
          ∂(sourceRetainedJoint (Λ.condKernel z) (axis (VisitInitialEntropyProductParams.β a)
            (VisitInitialEntropyProductParams.e D ζ a)) (VisitInitialEntropyProductParams.β a)).fst ∂Λ.fst
  have hs:s∈Icc (0:ℝ) (1/16):=VisitGaussianDirection.sampleLength_small g₁ g₂
  have hK:(∫⁻p,Kp p ∂bracketMeasure D.L)=row:=
    V0903QuantitativeCurvature.at_length D H C ec (dJ.of_le (by norm_num)) Λ ζ u k hk s hs
  have dH:Continuous Hess:=hessianRoot_continuous _ _ psd
  have mZ:Measurable Z₀:=(rel (ldir η)).1.measurable
  have iZ:MemLp Z₀ 2 μ:=(rel (ldir η)).2.mono_exponent (by norm_num)
  have iF:MemLp F₀ 2 μ:=(rel (act η-ldir η)).2.mono_exponent (by norm_num)
  have mH:Measurable HZ:=VisitTerminalTrueCurvaturePrice.meas y measurable_fst Hess dH.stronglyMeasurable Z₀ mZ
  have iH:MemLp HZ 2 μ:=VisitTerminalThreeMarkBudget.weighted_mem μ y measurable_fst Hess dH.stronglyMeasurable _ bH Z₀ mZ iZ
  have mbody:Measurable body:=Measurable.of_eval (fun j : Fin m=>(peek j.castSucc).continuous.measurable)
  let ju:=average D.L (fun p=>high U η p+high F₀ η p)
  let ku:=average D.L (high HZ η)
  obtain ⟨nj,nk,jb,kb⟩:=V0903QuantitativeNoisyAverage.actual (by exact_mod_cast D.pars.2.2 : 1≤(D.L:ℝ))
    μ y measurable_fst body mbody x x.continuous.measurable η U F₀ HZ cu.measurable (rel (act η-ldir η)).1.measurable mH
    (iu.mono_exponent (by norm_num)) iF iH Ω Kp (by
      intro p hp
      obtain ⟨ck,pk,lk⟩:=hk p hp.1.le
      obtain ⟨j,k'⟩:=V0903QuantitativeNoisySource.actual D hd H C₀ C ec es hist step time g₁ g₂ ζ i hp.1.le
        (k p) ck pk (v p) lk f cf pf lf (dJ.of_le (by norm_num))
      refine ⟨j,?_⟩
      change ENNReal.ofReal (high HZ η p)=_ at k'
      change ENNReal.ofReal (high HZ η p)=Kp p
      refine k'.trans ?_
      dsimp only [Kp]
      apply lintegral_congr
      intro z
      have gain_eq : VisitCoefficientJointHessianPrice.gain p=precisionGain p := rfl
      simp only [VisitInitialEntropyProductParams.β,VisitInitialEntropyProductParams.e,
        VisitInitialEntropyProductParams.s,VisitInitialEntropyProductParams.p,VisitTerminalCharts.clip_eq hs,
        max_eq_right hp.1.le,gain_eq]; rfl)
  have ke:ku=row.toReal:=by
    change ENNReal.ofReal ku=∫⁻p,Kp p ∂bracketMeasure D.L at kb
    have h:=congrArg ENNReal.toReal (kb.trans hK)
    rwa [ENNReal.toReal_ofReal nk] at h
  have ne:0≤eStar:=by dsimp [eStar];positivity
  refine ⟨ju+eStar,add_nonneg nj ne,?_,?_⟩
  · rw [ENNReal.ofReal_add nj ne];exact add_le_add jb le_rfl
  · rw [←ke]
    have hμ : IsProbabilityMeasure μ := oldP
    have hZ : MemLp (momentum f (ldir η)) 2 μ := iZ
    have hF : MemLp (momentum f (act η-ldir η)) 2 μ := iF
    have hRow : VisitTerminalOriginalNoisyEndpointStatement.Bound D μ f η i B I K J dJ := hBound
    have paid := @bound_signed m d D μ hμ f η i J dJ B I K hZ hF hRow
    have jEq : average D.L (fun p=>upperPhysical μ η (position f J) p+
        upperPhysical μ η (momentum f (act η-ldir η)) p)=ju := rfl
    have kEq : average D.L (upperPhysical μ η (marked (fun t : State d (m+1)=>t.1)
        (hessianRoot J (dJ.of_le (by norm_num))) (momentum f (ldir η))))=ku := rfl
    have eEq : endpointAllowance D.L I K=eStar := rfl
    have bEq : priceFactor D.L B=b := rfl
    dsimp only at paid
    simpa only [signedGap,jEq,kEq,eEq,bEq] using paid

set_option maxHeartbeats 1000000 in
theorem actual {d : ℕ} (D:Data d) (hd:0<d) (H:D.H=(D.H-1)+1)
    (C₀ C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec:⇑C=chartMap D.frame 0 0)
    (es:⇑C=shearAmbient (p:=D.p) (h:=D.H-1) (1/2) ∘ ⇑C₀)
    (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p D.H)
    (i:Fin (physicalCount D.p (D.H-1)+Wn D.p (D.H-1)))
    (k:ℝ→Joint (Space d)→ℝ)(v:ℝ→Fin (M D.p (D.H-1))→ℝ)(u:D.ClockChoice) :
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let X:=Space d
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let _prior':=heatLaw prior (r^2)
    let J:=smoothedPotential prior r
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
    let m:=physicalCount D.p h+Wn D.p h
    let s:=sampleLength (1/16) g₁ g₂
    let ζh:Reduction D.p (h+1):=H ▸ ζ
    let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η:Fin m→ℝ:=fun j=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) R (j.cast e.symm)
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R)).map C

    let γ:=stdGaussian X
    let y:=fun z:State d (m+1)=>z.1
    let b₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let x:=peek (d:=d) (Fin.last m)
    let _high:=upper μ y b₀ x

    (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (toLp 2)=
        densityLaw (stdGaussian (Joint X)) (k p)) →
    ∀(f:State d (m+1)→ℝ),Continuous f→(∀z,0<f z)→μ=densityLaw (vol d (m+1)) f→
    ∀(dJ:ContDiff ℝ 4 J)(B I K:ℝ),0≤I→0≤K→
    VisitTerminalOriginalNoisyEndpointStatement.Bound D μ f η i B I K J dJ →
    let full:=μ.prod γ
    let P:=full.prod γ
    let U:=position f J
    let Z₀:=momentum f (ldir η)
    let F₀:=momentum f (act η-ldir η)
    let L:=fun h p=>V0903QuantitativeSignedRead.signed P (lo y b₀ x η i h p)
      (fun z=>U z.1.1) (fun z=>Z₀ z.1.1+(1+h) • F₀ z.1.1)
    let Ω:=fun p=>V0903QuantitativeOmega.native D H Λ ζ C₀ C J (k p) s p (v p)
    let eStar:=(2:ℝ)^(-4*(D.L:ℝ))*(1+I+K)
    let row:=D.Z V0903QuantitativeCurvature.time.2 u Λ ζ none s
    let b:=exp 2+2*((2*(4*VisitGeneralMixedNormalize.price B D.L (1/8) (1/2))*exp 3)*(exp 2+1))
    ∃j:ℝ,0≤j ∧ ENNReal.ofReal j≤(∫⁻p,Ω p ∂bracketMeasure D.L)+ENNReal.ofReal eStar ∧
      average D.L (fun p=>|L (1/p) p-L 0 p|)≤ b*(j+sqrt (j*(row.toReal+eStar))):=by
  intro h ξ X prior r prior' J Λ _ m s ζh e R η μ γ y body x high hk f cf pf lf dJ B I K nI nK
    hBound full P U Z₀ F₀ L Ω eStar row b
  obtain ⟨j,nj,jb,bound⟩ := @actual_signedGap d D hd H C₀ C ec es hist step time g₁ g₂ ζ i k v u
    hk f cf pf lf dJ B I K nI nK hBound
  change signedGap D.L μ f J η i≤_ at bound
  have hRow (h p : ℝ) : signedPhysicalPair μ η i (position f J) (momentum f (ldir η))
      (momentum f (act η-ldir η)) h p=L h p := rfl
  refine ⟨j,nj,jb,?_⟩
  simpa only [signedGap,hRow] using bound
end
end ColdStartV13.V0903QuantitativeNoisySample
#assert_standard_axioms ColdStartV13.V0903QuantitativeNoisySample.actual_signedGap
#assert_standard_axioms ColdStartV13.V0903QuantitativeNoisySample.actual
