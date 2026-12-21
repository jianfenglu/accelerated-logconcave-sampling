import ColdStartV13.V0903QuantitativeLiftedSource
import ColdStartV13.V0903QuantitativeSecondPrice
import ColdStartV13.V0903QuantitativeSignedComparison
import ColdStartV13.V0903QuantitativeOmega
import ColdStartV13.VisitStackAuxiliaryFixedLengthDensity

/-! Fixed sampled-length signed transfer with no new analytic hypothesis.
The selected full tree U/E/W Ω bounds the position contribution at p;
the second term on the RHS is the very first summand in PrecisionData.F. -/
namespace ColdStartV13.V0903QuantitativeSignedSource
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
open VisitStackAuxiliaryFixedLengthObservedLaw (observed wide_integral)
open VisitTerminalActualUpperLaw (equiv unpack)
open scoped MeasureTheory ContDiff ENNReal
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size


/-- The original diagonal comparison with its upper position charge already
paid. This is stated on a generic native tape to separate the comparison
from elaboration of the scheduled chart and its concrete measure. -/
private theorem comparison_paid {d m:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ]
    (f Z E:State d (m+1)→Space d)(mf:Measurable f)
    (iF:MemLp f 2 μ)(iZ:MemLp Z 2 μ)(iE:MemLp E 2 μ)
    (u z:VisitTerminalActualUpperLaw.Block d m→Space d)(mu:StronglyMeasurable u)(mz:StronglyMeasurable z)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p)(a:ℝ):
    let γ:=stdGaussian (Space d)
    let β:=VisitTerminalRankLift.gain p
    let y:=fun t:State d (m+1)=>t.1
    let D:=fun t:State d (m+1)=>fun j:Fin m=>peek j.castSucc t
    let x:=peek (d:=d) (Fin.last m)
    let B:=μ.prod γ
    let P:=B.prod γ
    let H:=hi y D x η p
    let L:=lo y D x η i (1/p) p
    let table:=MeasurableSpace.comap L inferInstance
    let old:=fun t:(State d (m+1)×Space d)×Space d=>Z t.1.1+(1+1/p) • E t.1.1
    let w:=P[fun t=>β • old t|table]
    let K:=V0903QuantitativeJointUpper.two (fun t=>(y t,D t)) x p (rho η)⁻¹
    B[f ∘ Prod.fst|MeasurableSpace.comap H inferInstance]=ᵐ[B] u ∘ H →
    B[Z ∘ Prod.fst|MeasurableSpace.comap H inferInstance]=ᵐ[B] z ∘ H →
    MemLp u 2 (B.map H) → MemLp z 2 (B.map H) →
    (∫t,‖u t‖^2 ∂B.map H)≤a →
    |V0903QuantitativeSignedRead.signed B H (f ∘ Prod.fst) (Z ∘ Prod.fst)-
      V0903QuantitativeSignedRead.signed (mA:=Prod.instMeasurableSpace) P L (fun t=>f t.1.1) old|≤
      (a+(∫t,‖z (K t)-β⁻¹ • w t‖^2 ∂P))/2:=by
  intro γ β y D x B P H L table old w K hu hz iu iz ha
  let : MeasurableSpace ((State d (m+1)×Space d)×Space d):=Prod.instMeasurableSpace
  have my:Measurable y:=measurable_fst
  have mD:Measurable D:=Measurable.of_eval (fun j:Fin m=>(peek j.castSucc).continuous.measurable)
  have mx:Measurable x:=x.continuous.measurable
  have c:=V0903QuantitativeSignedComparison.actual μ y D x my mD mx f Z E mf iF iZ iE
    u z mu mz η i mass hp hu hz iu iz
  exact c.trans (div_le_div_of_nonneg_right (add_le_add ha le_rfl) (by norm_num : (0:ℝ)≤2))

set_option maxHeartbeats 800000 in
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

    let γ:=stdGaussian X
    let y:=fun z:State d (m+1)=>z.1
    let b₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let x:=peek (d:=d) (Fin.last m)
    let β:=precisionGain p
    (momentumObservedLaw Λ β (sqrt (1-β^2))).map (toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀(f:State d (m+1)→ℝ),Continuous f→(∀z,0<f z)→μ=densityLaw (vol d (m+1)) f→
    ∀_hJ:ContDiff ℝ 2 J,
    let Ω:=V0903QuantitativeOmega.native D H Λ ζ C₀ C J k s p v
    let B:=μ.prod γ
    let P:=B.prod γ
    let O:=hi y b₀ x η p
    let L:=lo y b₀ x η i (1/p) p
    let row:=MeasurableSpace.comap L inferInstance
    let oldU:=position f J
    let oldZ:=momentum f (ldir η)
    let oldE:=momentum f (act η-ldir η)
    let old:=fun t:(State d (m+1)×X)×X=>oldZ t.1.1+(1+1/p) • oldE t.1.1
    let w:=P[fun t=>β • old t|row]
    let K:=V0903QuantitativeJointUpper.two (fun t=>(y t,b₀ t)) x p (rho η)⁻¹
    let zβ:=observedMark k p (column ζh s p) C ∘ unpack ∘ K
    let A:=V0903QuantitativeSignedRead.signed B O (oldU ∘ Prod.fst) (oldZ ∘ Prod.fst)
    let B₁:=V0903QuantitativeSignedRead.signed (mA:=Prod.instMeasurableSpace) P L
      (fun t=>oldU t.1.1) old
    let b:=column ζh s p
    let field:=obs C (raw k b)
    let Haar:=densityLaw (vol d (m+1)) field
    Ω≠⊤ →
      A=(∫t,inner ℝ (VisitStackAuxiliaryBPObservedMarks.U (field ∘ unpack) J (pack t)) (observedMark k p b C t) ∂Haar) ∧
      |A-B₁|≤(Ω.toReal+(∫t,‖zβ t-β⁻¹ • w t‖^2 ∂P))/2:=by
  intro h ξ X prior r prior' J Λ _ m s ζh e R η μ γ y b₀ x β lk f cf pf lf hJ Ω B P O L row oldU oldZ oldE oldMark w K zβ A B₁ col field Haar hΩ
  let : MeasurableSpace ((State d (m+1)×X)×X):=Prod.instMeasurableSpace
  let : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  obtain ⟨_,allOld⟩:=VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨_,hξ,C',⟨T,eT,_⟩,cc,ic,_,sp,tr,rows,old⟩:=allOld D
  have eh : C=C' := Equiv.ext (fun x=>congrFun (ec.trans
    (V0903SelectedChart.actual D.frame D.p1 0 0 C' T eT (rows 0 0)).symm) x)
  rw [←eh] at old cc ic sp tr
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
  let W:=observedMark k p b C
  let em:State d (m+1)≃ᵐVisitTerminalActualUpperLaw.Block d m:=(equiv d m).toHomeomorph.toMeasurableEquiv
  have hr:0<r:=by dsimp [r];norm_num
  have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  obtain ⟨dj,_,_,_,_,lj,psd,bH⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  obtain ⟨_,_,cg,pg,lT⟩:=VisitStackAuxiliaryBPActualUpperDensity.actual D.frame h ξ hist step (h+1)
    (Wn D.p h) time D.p1 g₁ g₂ _ (paths_inj D.p h) R hR₀ hR₁ hp k hk pk e C cc ic sp tr lk
  have eb:b=column ζh s p :=
    congrArg (fun a : Fin m→ℝ=>observedColumn (spareCompletion a) (Fin.last m) (precisionGain p))
      (VisitStackAuxiliaryCompactColumn.literal ζh g₁ g₂).symm
  have hs:s∈Icc (0:ℝ) (1/16):=VisitGaussianDirection.sampleLength_small g₁ g₂
  have law:observed Λ ζ s p H C=ν:=by
    change observed Λ ζ s p H C=densityLaw (vol d (m+1)) (obs C (raw k b))
    rw [eb]
    exact (VisitStackAuxiliaryFixedLengthDensity.actual Λ D.p1 ζ H hs hp k hk pk lk C cc ic).1
  have fh:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfour
  have mW:Measurable W:=(VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b C ic.continuous k hk pk).measurable
  let U:=VisitStackAuxiliaryBPObservedMarks.U (g ∘ unpack) J
  let E:=V0903QuantitativeArray.E g J k p b C
  let V:=fun u:State d (m+1)=>ENNReal.ofReal (‖U (pack u)‖^2+‖E u‖^2)
  have cu:=VisitStackAuxiliaryBPObservedMarks.U_continuous _ (cg.comp (equiv d m).symm.contDiff)
    (fun z=>pg _) J hJ
  have ma:Continuous (V0903QuantitativeResidual.array (X:=X) (A:=ArraySpace (m+1) d)):=by
    unfold V0903QuantitativeResidual.array;fun_prop
  have mE:Measurable E:=(ma.measurable.comp (measurable_fderiv ℝ _)).sub ((lift _).continuous.measurable.comp mW)
  have mV:Measurable V:=(((cu.measurable.comp em.measurable).norm.pow_const 2).add (mE.norm.pow_const 2)).ennreal_ofReal
  have leV:(∫⁻u,V u ∂ν)≤Ω:=by
    rw [←law,observed,lintegral_map mV (cc.continuous.measurable.comp (measurable_take H))]
    apply lintegral_mono
    intro t
    dsimp only [V,U,E,g,Ω,V0903QuantitativeOmega.native,Function.comp_apply]
    rw [congrFun es (take H t),eb]
    exact le_add_of_nonneg_right bot_le
  obtain ⟨iu,eu⟩:=V0903QuantitativeSecondPrice.projected μ oldM f (df.of_le (by simp)) pf lf fh J hJ lj η i hη hp k hk pk C cc ic sp tr lT (ne_top_of_le_ne_top hΩ leV)
  obtain ⟨iz,ez⟩:=V0903QuantitativeLiftedSource.upper D hd C ec hist step time g₁ g₂ ζh i hp k hk pk lk f cf pf lf
  have lawPack:B.map O=ν.map pack:=lT
  have mPack:Measurable (pack (d:=d) (m:=m)):=em.measurable
  have en:ENNReal.ofReal (∫u,‖U u‖^2 ∂B.map O)≤Ω:=by
    have eNorm : (∫⁻u,ENNReal.ofReal (‖U u‖^2) ∂ν.map pack)=
        ∫⁻t,ENNReal.ofReal (‖U (pack t)‖^2) ∂ν :=
      lintegral_map (μ:=ν) (cu.measurable.norm.pow_const 2).ennreal_ofReal mPack
    rw [ofReal_integral_eq_lintegral_ofReal (iu.integrable_norm_pow' (p:=2)) (ae_of_all _ fun _=>sq_nonneg _),
      lawPack,eNorm]
    refine (lintegral_mono (fun t=>?_)).trans leV
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg ‖E t‖))
  have ub:(∫u,‖U u‖^2 ∂B.map O)≤Ω.toReal:=(ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).1 (by rwa [ENNReal.ofReal_toReal hΩ])
  obtain ⟨rel,_,_,mold,iuOld⟩:=VisitTerminalOriginalPhaseVectors.actual μ oldM f (df.of_le (by simp)) pf fh J lj
  have mT:Measurable b₀:=Measurable.of_eval (fun j : Fin m=>(peek j.castSucc).continuous.measurable)
  have my:Measurable y:=measurable_fst
  have mO:Measurable O:=(VisitTerminalCalibratedDirect.measurable_hi y my b₀ mT x x.continuous.measurable η).comp measurable_prodMk_left
  have mZ:Measurable (W ∘ unpack):=mW.comp em.symm.measurable
  have left:=V0903QuantitativeSignedRead.represented B O mO (oldU ∘ Prod.fst) (oldZ ∘ Prod.fst)
    U (W ∘ unpack) cu.stronglyMeasurable mZ.stronglyMeasurable eu ez
  constructor
  · let F:=fun u:VisitTerminalActualUpperLaw.Block d m=>inner ℝ (U u) ((W ∘ unpack) u)
    have mF:StronglyMeasurable F:=cu.stronglyMeasurable.inner mZ.stronglyMeasurable
    have eqA:A=∫u,F u ∂B.map O:=left.symm
    have eqP:(∫u,F u ∂ν.map pack)=∫t,F (pack t) ∂ν :=
      integral_map (μ:=ν) mPack.aemeasurable mF.aestronglyMeasurable
    have eqF:(fun t:State d (m+1)=>F (pack t))=fun t=>inner ℝ (U (pack t)) (W t):=by
      funext t
      change inner ℝ (U (pack t)) (W (unpack (pack t)))=inner ℝ (U (pack t)) (W t)
      rw [show unpack (pack t)=t from em.symm_apply_apply t]
    rw [eqA,lawPack,eqP,eqF]
    dsimp only [U,W,ν,g,col,field,Haar]
    rw [eb]
  · let q:=∫t,‖(W ∘ unpack) (K t)-β⁻¹ • w t‖^2 ∂P
    have i₁:MemLp oldU 2 μ:=iuOld.mono_exponent (by norm_num)
    have i₂:MemLp oldZ 2 μ:=((rel (ldir η)).2).mono_exponent (by norm_num)
    have i₃:MemLp oldE 2 μ:=((rel (act η-ldir η)).2).mono_exponent (by norm_num)
    have cmp := comparison_paid (d:=d) (m:=m) μ oldU oldZ oldE mold.measurable i₁ i₂ i₃
      U (W ∘ unpack) cu.stronglyMeasurable mZ.stronglyMeasurable η i hη hp Ω.toReal eu ez iu iz ub
    have hz (t:(State d (m+1)×X)×X) : (W ∘ unpack) (K t)=zβ t :=
      congrArg (fun c=>observedMark k p c C (unpack (K t))) eb
    have eqQ:q=∫t,‖zβ t-β⁻¹ • w t‖^2 ∂P:=
      integral_congr_ae (ae_of_all _ fun t=>congrArg (fun a=>‖a-β⁻¹ • w t‖^2) (hz t))
    rw [←eqQ]
    dsimp only [A,B₁,q,β,B,P,O,L,row,w,oldMark,γ,y,b₀,x,K,X,VisitTerminalRankLift.gain,precisionGain] at cmp ⊢
    exact cmp

end
end ColdStartV13.V0903QuantitativeSignedSource
#assert_standard_axioms ColdStartV13.V0903QuantitativeSignedSource.actual
