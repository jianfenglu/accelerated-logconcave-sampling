import ColdStartV13.V0903QuantitativeLiftedSource
import ColdStartV13.V0903QuantitativeSecondPrice
import ColdStartV13.V0903QuantitativeCurvatureRead
import ColdStartV13.V0903QuantitativeCurvature
import ColdStartV13.V0903QuantitativeOmega
import ColdStartV13.VisitStackAuxiliaryFixedLengthDensity

/-! Prices for both endpoint terms on the *physical noisy row*.
The old f may be the actual witness already selected for Bound.
The Hessian charge is an identity with the genuine root-load integrand,
not a substitution of sup_x ‖H(x)‖ for the curvature-mark correlation. -/
namespace ColdStartV13.V0903QuantitativeNoisySource
open Set Real MeasureTheory ProbabilityTheory InformationTheory WithLp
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
open scoped MeasureTheory ContDiff ENNReal
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

set_option maxHeartbeats 1200000 in
theorem actual {d : ℕ} (D:Data d) (hd:0<d) (H:D.H=(D.H-1)+1)
    (C₀ C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec:⇑C=chartMap D.frame 0 0)
    (es:⇑C=shearAmbient (p:=D.p) (h:=D.H-1) (1/2) ∘ ⇑C₀)
    (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p D.H)
    (i:Fin (physicalCount D.p (D.H-1)+Wn D.p (D.H-1))) {p:ℝ} (hp:10≤p)
    (k:Joint (Space d)→ℝ) (hk:ContDiff ℝ 2 k) (pk:∀x,0<k x)
    (v:Fin (M D.p (D.H-1))→ℝ) :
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
    let high:=upper μ y b₀ x
    let β:=precisionGain p
    (momentumObservedLaw Λ β (sqrt (1-β^2))).map (toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀(f:State d (m+1)→ℝ),Continuous f→(∀z,0<f z)→μ=densityLaw (vol d (m+1)) f→
    ∀hJ:ContDiff ℝ 2 J,
    ENNReal.ofReal (high (position f J) η p+high (momentum f (act η-ldir η)) η p)≤
      V0903QuantitativeOmega.native D H Λ ζ C₀ C J k s p v ∧
    ENNReal.ofReal (high (marked y (hessianRoot J hJ) (momentum f (ldir η))) η p)=
      ∫⁻ x,∫⁻ w,V0903QuantitativeCurvature.squared D H C hJ k ζ s p x w
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis β (full β (retained D.p D.H ζ s))) β).fst ∂Λ.fst:=by
  intro h ξ X prior r prior' J Λ _ m s ζh e R η μ γ y b₀ x high β lk f cf pf lf hJ
  let : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  obtain ⟨_,allOld⟩:=VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨_,hξ,C',⟨T,eT,_⟩,cc,ic,_,sp,tr,rows,old⟩:=allOld D
  have eh : C=C' := Equiv.ext (fun x=>congrFun (ec.trans
    (V0903SelectedChart.actual D.frame D.p1 0 0 C' T eT (rows 0 0)).symm) x)
  -- Keep the chart named in the statement, not the native alias carried by eT.
  rw [←eh] at cc ic sp tr old
  obtain ⟨oldP,oldM,f',lf',df,pf',_,_,hfour⟩:=old hist step time g₁ g₂ ζh
  let : IsProbabilityMeasure μ:=oldP
  let : (vol d (m+1)).IsAddHaarMeasure:=by unfold vol;infer_instance
  have ef:f'=f:=VisitTerminalSameDensityTame.same _ f' f df.continuous cf
    (fun z=>(pf' z).le) (fun z=>(pf z).le) (lf'.symm.trans lf)
  subst f'
  have hR₀(j):0≤R j:=(reduceAt_mem ζh (j.cast e)).1
  have hR₁(j):R j≤1:=(reduceAt_mem ζh (j.cast e)).2
  have hη:∑j,(η j)^2≤1/128:=(VisitTerminalOriginalCompactEta.actual D.p1 g₁ g₂ ζh).1

  let b:=observedColumn (spareCompletion η) (Fin.last m) β
  let g:=obs C (raw k b)
  let ν:=densityLaw (vol d (m+1)) g
  let T:=hi y b₀ x η p
  let B:=μ.prod γ
  let HS:=hessianRoot J hJ
  let Z:=momentum f (ldir η)
  let W:=observedMark k p b C
  let em:State d (m+1)≃ᵐVisitTerminalActualUpperLaw.Block d m:=(equiv d m).toHomeomorph.toMeasurableEquiv
  let HSread:=fun u:State d (m+1)=>ENNReal.ofReal (‖HS u.1 (W u)‖^2)
  have hr:0<r:=by dsimp [r];norm_num
  have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  obtain ⟨dj,_,_,_,_,lj,psd,bH⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  obtain ⟨_,_,cg,pg,lT⟩:=VisitStackAuxiliaryBPActualUpperDensity.actual D.frame h ξ hist step (h+1)
    (Wn D.p h) time D.p1 g₁ g₂ _ (paths_inj D.p h) R hR₀ hR₁ hp k hk pk e C cc ic sp tr lk
  have eb : b=column ζh s p :=
    congrArg (fun a : Fin m→ℝ=>observedColumn (spareCompletion a) (Fin.last m) (precisionGain p))
      (VisitStackAuxiliaryCompactColumn.literal ζh g₁ g₂).symm
  have hs:s∈Icc (0:ℝ) (1/16):=VisitGaussianDirection.sampleLength_small g₁ g₂
  have law:observed Λ ζ s p H C=ν:=by
    change observed Λ ζ s p H C=densityLaw (vol d (m+1)) (obs C (raw k b))
    rw [eb]
    exact (VisitStackAuxiliaryFixedLengthDensity.actual Λ D.p1 ζ H hs hp k hk pk lk C cc ic).1
  have fh : VisitPostChartFourthTransport.fourth μ f≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfour
  have df₂ : ContDiff ℝ 2 f := df.of_le (by simp)
  have mW:Measurable W:=(VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b C ic.continuous k hk pk).measurable
  constructor
  · have pr:=V0903QuantitativeSecondPrice.noisyRows μ oldM f df₂ pf lf fh J hJ lj η i hη hp k hk pk C cc ic sp tr lT
    apply pr.trans
    let U:=fun u:State d (m+1)=>VisitStackAuxiliaryBPObservedMarks.U (g ∘ unpack) J (pack u)
    let E:=V0903QuantitativeArray.E g J k p b C
    let V:=fun u:State d (m+1)=>ENNReal.ofReal (‖U u‖^2+‖E u‖^2)
    have ma:Continuous (V0903QuantitativeResidual.array (X:=X) (A:=ArraySpace (m+1) d)):=by
      unfold V0903QuantitativeResidual.array;fun_prop
    have mE:Measurable E:=(ma.measurable.comp (measurable_fderiv ℝ _)).sub ((lift _).continuous.measurable.comp mW)
    have mU:Measurable U:=(VisitStackAuxiliaryBPObservedMarks.U_continuous _ (cg.comp (equiv d m).symm.contDiff)
      (fun z=>pg _) J hJ).measurable.comp em.measurable
    have mV:Measurable V:=((mU.norm.pow_const 2).add (mE.norm.pow_const 2)).ennreal_ofReal
    change (∫⁻u,V u ∂ν)≤_
    have mObserve : Measurable (⇑C ∘ take H) :=
      cc.continuous.measurable.comp (measurable_take H)
    rw [←law,observed,lintegral_map mV mObserve]
    apply lintegral_mono
    intro u
    dsimp only [V,U,E,g,V0903QuantitativeOmega.native,Function.comp_apply]
    rw [congrFun es (take H u),eb]
    exact le_add_of_nonneg_right bot_le
  · obtain ⟨_,ce⟩:=V0903QuantitativeLiftedSource.upper D hd C ec hist step time g₁ g₂ ζh i hp k hk pk lk f cf pf lf
    have mT:Measurable T:=(VisitTerminalCalibratedDirect.measurable_hi y measurable_fst b₀
      (Measurable.of_eval (fun i=>(peek i.castSucc).continuous.measurable)) x x.continuous.measurable η).comp
      (measurable_const.prodMk measurable_id)
    have hz : Continuous Z ∧ MemLp Z 4 μ :=
      (VisitTerminalOriginalPhaseVectors.actual μ oldM f df₂ pf fh J lj).1 (ldir η)
    let ZB : State d (m+1) × X→X := Z ∘ Prod.fst
    have mZB : Measurable ZB := hz.1.measurable.comp measurable_fst
    have iZ : MemLp Z 2 μ := hz.2.mono_exponent (by norm_num)
    have iZB : MemLp ZB 2 B := iZ.comp_fst γ
    have hS : Continuous HS := hessianRoot_continuous J hJ psd
    have bHS : ∀ u : X,‖HS u‖≤sqrt D.a := bH
    have read := V0903QuantitativeCurvatureRead.actual
      (A:=State d (m+1) × X) (B:=VisitTerminalActualUpperLaw.Block d m) (Y:=X) (X:=X)
      B T mT (fun u=>u.1.1) (measurable_fst.comp measurable_fst)
      HS hS.stronglyMeasurable bHS ZB mZB iZB (W ∘ unpack) (mW.comp em.symm.measurable) ce
    have ev:Continuous (fun w:(X→L[ℝ]X)×X=>w.1 w.2):=by fun_prop
    have mHS:Measurable HSread:=((ev.measurable.comp ((hS.measurable.comp measurable_fst).prodMk mW)).norm.pow_const 2).ennreal_ofReal
    refine read.trans ?_
    have lT' : B.map T=ν.map em := lT
    -- Expose the literal packed Hessian read before applying the map formula.
    change (∫⁻ v,(HSread ∘ ⇑em.symm) v ∂B.map T)=_
    rw [lT',lintegral_map (mHS.comp em.symm.measurable) em.measurable]
    change (∫⁻u,HSread (em.symm (em u)) ∂ν)=_
    simp only [MeasurableEquiv.symm_apply_apply]
    rw [←law,wide_integral Λ ζ s p H C cc.continuous.measurable HSread mHS]
    dsimp only [HSread,W,V0903QuantitativeCurvature.squared]
    rw [eb]
    -- The two Hessian labels unfold to the same half-time potential.
    exact lintegral_congr (fun _=>lintegral_congr (fun _=>rfl))
end
end ColdStartV13.V0903QuantitativeNoisySource
#assert_standard_axioms ColdStartV13.V0903QuantitativeNoisySource.actual
