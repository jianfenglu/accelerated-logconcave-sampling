import ColdStartV13.V0903QuantitativeFirstSource
import ColdStartV13.V0903QuantitativeJointUpper
import ColdStartV13.V0903LiftedPrecision
import ColdStartV13.V0903DiagonalNativeTower
import ColdStartV13.VisitTerminalRoughBPSourceMoments
import ColdStartV13.VisitTerminalRoughCanonicalSource
import ColdStartV13.VisitTerminalRoughOriginalZCE
import ColdStartV13.VisitEdropOriginalLikelihoodBorel

/-! The old-to-upper projection and its normalized OU derivative on the
actual full two-innovation native tape. The fixed old Haar density from
the noisy-row/rate theorem may be passed without additional score
integrability, fourth-moment bounds or conditional-version assumptions. -/
namespace ColdStartV13.V0903QuantitativeLiftedSource
open Set Real MeasureTheory ProbabilityTheory InformationTheory WithLp
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead
open VisitReducedInitialRow VisitReducedArrayGainGeometry VisitActualMixedGainTape VisitController
open VisitTerminalUnitTaggedDensity VisitActualTraceSlots
open ClockScheduledRetainedColumn (Reduction)
open ClockScheduledHstarPrice (Data)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open VisitStackAuxiliaryCompactColumn (reduceAt reduceAt_mem)
open VisitStackAuxiliaryFullLabels (M paths paths_inj)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSubarrayCoordinates (spareCompletion)
open VisitSparePhysical (observedColumn precisionGain)
open VisitTerminalActualUpperLaw (Block equiv pack unpack)
open VisitTerminalCalibratedDirect (lo hi)
open VisitTerminalPaddedFrame (rho ldir dirs)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitTerminalComplementLift (vec)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitEdropNativeImpulseMap (chartMap)
open VisitActualNativeMomentumEnergy (observedMark)
open V0903QuantitativeJointUpper (one two)
open V0903QuantitativeFirstSource (fullKL)
open ExponentialSquareMoment
open RelativeDeBruijn (densityLaw)
open GibbsCurvature HeatTail GaussianConvolution
open private gamma_open from ColdStartV13.VisitEdropOriginalLikelihoodBorel
open scoped ContDiff ENNReal MeasureTheory
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

theorem bundle {d : ℕ} (D:Data d) (hd:0<d)
    (C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1))) (ec:⇑C=chartMap D.frame 0 0)
    (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p ((D.H-1)+1))
    (i:Fin (physicalCount D.p (D.H-1)+Wn D.p (D.H-1))) {p:ℝ} (hp:10≤p)
    (k:Joint (Space d)→ℝ) (hk:ContDiff ℝ 2 k) (pk:∀z,0<k z) :
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let X:=Space d
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let prior':=heatLaw prior (r^2)
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let m:=physicalCount D.p h+Wn D.p h
    let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let R:=fun j=>reduceAt ζ (j.cast e)
    let η:Fin m→ℝ:=fun j=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) R (j.cast e.symm)
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R)).map C
    let γ:=stdGaussian X
    let P:=(μ.prod γ).prod γ
    let s:=fun z:State d (m+1)=>(pack z).1
    let x:=peek (Fin.last m) (d:=d)
    let δ:=(rho η)⁻¹
    let b:=observedColumn (spareCompletion η) (Fin.last m) (precisionGain p)
    let zβ:=observedMark k p b C ∘ unpack ∘ two s x p δ
    let F:=lo (fun z:State d (m+1)=>z.1) (fun z j=>peek j.castSucc z) x η i (1/p) p
    let table:=MeasurableSpace.comap F inferInstance
    (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (toLp 2)=
      densityLaw (stdGaussian (Joint X)) k →
    ∀(f:State d (m+1)→ℝ),Continuous f→(∀z,0<f z)→μ=densityLaw (vol d (m+1)) f→
    let K:=fun q=>(fullKL prior' μ η q).toReal
    (MemLp zβ 2 P ∧ (P[(fun z=>momentum f (ldir η) z.1.1)|table]=ᵐ[P] P[zβ|table]) ∧
      DifferentiableAt ℝ K p ∧ 2*(1+p)^2*deriv K p=∫z,‖zβ z‖^2 ∂P) ∧
      let O:=hi (fun t:State d (m+1)=>t.1) (fun t j=>peek j.castSucc t) x η p
      let Z:=observedMark k p b C ∘ unpack
      MemLp Z 2 ((μ.prod γ).map O) ∧
        (μ.prod γ)[momentum f (ldir η) ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ] Z ∘ O := by
  intro h ξ X prior r prior' Λ m e R η μ γ P s x δ b zβ F table lk f cf pf lf K
  let : MeasurableSpace ((State d (m+1)×X)×X) := Prod.instMeasurableSpace
  let : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  obtain ⟨_,allOld⟩:=VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨_,hξ,C',⟨T,eT,_⟩,cc,ic,_,sp,tr,rows,old⟩:=allOld D
  have eh : C=C' := Equiv.ext (fun w=>congrFun (ec.trans
    (V0903SelectedChart.actual D.frame D.p1 0 0 C' T eT (rows 0 0)).symm) w)
  rw [←eh] at old cc ic sp tr
  obtain ⟨pm,hm,f',lf',cf',pf',tf,_,h4⟩:=old hist step time g₁ g₂ ζ
  let : IsProbabilityMeasure μ:=pm
  let : (vol d (m+1)).IsAddHaarMeasure:=by unfold vol;infer_instance
  have ef : f'=f:=VisitTerminalSameDensityTame.same (vol d (m+1)) f' f cf'.continuous cf
    (fun w=>(pf' w).le) (fun w=>(pf w).le) (lf'.symm.trans lf)
  subst f'
  have hf : ContDiff ℝ 2 f:=cf'.of_le (by simp)
  have hR₀(j):0≤R j:=(reduceAt_mem ζ (j.cast e)).1
  have hR₁(j):R j≤1:=(reduceAt_mem ζ (j.cast e)).2
  have hη : ∑j,(η j)^2≤1/128:=(VisitTerminalOriginalCompactEta.actual D.p1 g₁ g₂ ζ).1
  have hr : 0<r:=by dsimp [r];norm_num
  have hr' : r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  let : IsProbabilityMeasure prior:=(SmoothGibbsCurvature.v13_normalized_posterior_curvature
    D.hk D.pars.1 hr hr' D.hsc D.hU.differentiable_one D.hlip D.x₀ D.hmode).1
  let : IsProbabilityMeasure prior':=HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let ν:=prior'.prod ((stdGaussian (vec (Fin m×Fin d))).map V0903QuantitativeUpperReference.body)
  let : IsProbabilityMeasure ((stdGaussian (vec (Fin m×Fin d))).map (V0903QuantitativeUpperReference.body (m:=m) (d:=d))):=
    (Measure.isProbabilityMeasure_map_iff V0903QuantitativeUpperReference.measurable_body.aemeasurable).2 inferInstance
  let ν₀:=heatLaw prior 1
  let J₀:=smoothedPotential prior 1
  let J:=smoothedPotential prior r
  obtain ⟨hp₀,_,lJ₀,hKL,hK₀,P₀,lP₀,cP₀,pP₀,_⟩ := VisitTerminalRoughCanonicalSource.actual D h hξ hist step
  let : IsProbabilityMeasure ν₀:=hp₀
  obtain ⟨_,_,_,_,_,lJ,_,_⟩ := VisitTerminalOriginalTargetReference.actual D.hk D.pars.1
    D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  obtain ⟨k',ck',pk',lk',_,_,iz,_⟩:=VisitTerminalRoughBPSourceMoments.actual
    D.frame h hξ hist step (h+1) (Wn D.p h) time D.p1 g₁ g₂ _ (paths_inj D.p h) R hR₀ hR₁ hp
    P₀ cP₀.continuous (fun w=>(pP₀ w).le) J₀ lJ₀ ν₀ e C cc.continuous ic.continuous sp tr lP₀ hKL hK₀
  let : (stdGaussian (Joint X)).IsOpenPosMeasure:=gamma_open
  have ek : k'=k:=VisitTerminalSameDensityTame.same _ k' k ck'.continuous hk.continuous
    (fun w=>(pk' w).le) (fun w=>(pk w).le) (lk'.symm.trans lk)
  subst k'
  let O:=hi (fun z:State d (m+1)=>z.1) (fun z j=>peek j.castSucc z) x η p
  let W:=observedMark k p b C ∘ unpack
  let τ:=μ.prod γ
  have mW : Measurable W:=(VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b C
    ic.continuous k hk pk).measurable.comp (equiv d m).symm.continuous.measurable
  have mY:= (measurable_fst : Measurable (Prod.fst:State d (m+1)→Space d))
  have mT:Measurable (fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z):=
    Measurable.of_eval (fun j : Fin m=>(peek j.castSucc).continuous.measurable)
  have mS : Measurable s:=mY.prodMk mT
  have mx:Measurable x:=x.continuous.measurable
  have hn:δ^2<p:=by have u:=(dirs η i hη).2.2.2.2.2.2.2;dsimp only [δ];linarith
  have amp:=VisitTerminalPaddedSpareBound.amplitude η i hη hp
  have eqO:one s x p δ=O:=funext (fun z=>Prod.ext rfl (by
    dsimp only [one,VisitTerminalSpareNativeLaw.spareRead];rw [amp.1,amp.2];rfl))
  have mO : Measurable O:=by rw [←eqO];unfold one VisitTerminalSpareNativeLaw.spareRead;fun_prop
  have pres:=V0903QuantitativeJointUpper.preserving μ s x mS mx hn
  rw [eqO] at pres
  have iW:MemLp W 2 (τ.map O):=(memLp_map_measure_iff mW.aestronglyMeasurable mO.aemeasurable).2 iz
  have hfin:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top h4
  have ce:=VisitTerminalRoughOriginalZCE.actual D.frame h ξ hist step (h+1) (Wn D.p h) time D.p1
    g₁ g₂ _ (paths_inj D.p h) R hR₀ hR₁ hp k hk pk prior hr e C cc ic sp tr f hf pf J lJ
    pm hm hfin lf hη lk iz
  have vec:=(VisitTerminalOriginalPhaseVectors.actual μ hm f hf pf hfin J lJ).1 (ldir η)
  have tower:=V0903DiagonalNativeTower.actual μ _ _ x mY mT mx (momentum f (ldir η)) vec.1.measurable
    (vec.2.integrable (by norm_num)) W mW.stronglyMeasurable η i hη hp ce
  have mp:Measurable (pack (m:=m) (d:=d)):=(equiv d m).continuous.measurable
  have lowFin:=V0903OldPhysicalKL.finite_packed prior μ hm (sq_pos_of_pos hr) f lf tf pf
  have init:klDiv (μ.map pack) (ν.prod γ)≠⊤:=by
    have eq:=V0903QuantitativeUpperReference.packed (m:=m) prior'
    rw [←eq]
    exact ne_top_of_le_ne_top lowFin (klDiv_map_le μ _ mp)
  let g:=obs C (raw k b)
  obtain ⟨_,_,cg,pg,hO⟩:=VisitStackAuxiliaryBPActualUpperDensity.actual D.frame h ξ hist step (h+1)
    (Wn D.p h) time D.p1 g₁ g₂ _ (paths_inj D.p h) R hR₀ hR₁ hp k hk pk e C cc ic sp tr lk
  rw [VisitStackAuxiliaryBPPackMarks.density _ cg.continuous.measurable] at hO
  have dL:=V0903LiftedPrecision.actual μ ν prior hr η i hη hp k hk pk C cc ic sp tr init hO
    ((cg.comp (equiv d m).symm.contDiff).of_le (by norm_num)) (fun w=>pg _) iW
  refine ⟨⟨iW.comp_measurePreserving pres,tower.2.2,dL.1,dL.2.trans ?_⟩,iW,ce⟩
  let N:=fun w=>‖W w‖^2
  have mN:StronglyMeasurable N := (mW.norm.pow_const 2).stronglyMeasurable
  change (∫z,N (O z) ∂τ)=∫z,N (two s x p δ z) ∂P
  calc
    _=∫w,N w ∂τ.map O := (integral_map mO.aemeasurable mN.aestronglyMeasurable).symm
    _=∫w,N w ∂P.map (two s x p δ) := by rw [pres.map_eq]
    _=_ := integral_map pres.measurable.aemeasurable mN.aestronglyMeasurable

theorem actual {d : ℕ} (D:Data d) (hd:0<d)
    (C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1))) (ec:⇑C=chartMap D.frame 0 0)
    (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p ((D.H-1)+1))
    (i:Fin (physicalCount D.p (D.H-1)+Wn D.p (D.H-1))) {p:ℝ} (hp:10≤p)
    (k:Joint (Space d)→ℝ) (hk:ContDiff ℝ 2 k) (pk:∀z,0<k z) :
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let X:=Space d
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let prior':=heatLaw prior (r^2)
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let m:=physicalCount D.p h+Wn D.p h
    let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let R:=fun j=>reduceAt ζ (j.cast e)
    let η:Fin m→ℝ:=fun j=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) R (j.cast e.symm)
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R)).map C
    let γ:=stdGaussian X
    let P:=(μ.prod γ).prod γ
    let s:=fun z:State d (m+1)=>(pack z).1
    let x:=peek (Fin.last m) (d:=d)
    let δ:=(rho η)⁻¹
    let b:=observedColumn (spareCompletion η) (Fin.last m) (precisionGain p)
    let zβ:=observedMark k p b C ∘ unpack ∘ two s x p δ
    let F:=lo (fun z:State d (m+1)=>z.1) (fun z j=>peek j.castSucc z) x η i (1/p) p
    let table:=MeasurableSpace.comap F inferInstance
    (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (toLp 2)=
      densityLaw (stdGaussian (Joint X)) k →
    ∀(f:State d (m+1)→ℝ),Continuous f→(∀z,0<f z)→μ=densityLaw (vol d (m+1)) f→
    let K:=fun q=>(fullKL prior' μ η q).toReal
    MemLp zβ 2 P ∧ (P[(fun z=>momentum f (ldir η) z.1.1)|table]=ᵐ[P] P[zβ|table]) ∧
      DifferentiableAt ℝ K p ∧ 2*(1+p)^2*deriv K p=∫z,‖zβ z‖^2 ∂P := by
  intro h ξ X prior r prior' Λ m e R η μ γ P s x δ b zβ F table lk f cf pf lf K
  exact (bundle D hd C ec hist step time g₁ g₂ ζ i hp k hk pk lk f cf pf lf).1

theorem upper {d : ℕ} (D:Data d) (hd:0<d)
    (C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1))) (ec:⇑C=chartMap D.frame 0 0)
    (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p ((D.H-1)+1))
    (i:Fin (physicalCount D.p (D.H-1)+Wn D.p (D.H-1))) {p:ℝ} (hp:10≤p)
    (k:Joint (Space d)→ℝ) (hk:ContDiff ℝ 2 k) (pk:∀z,0<k z) :
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let X:=Space d
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let prior':=heatLaw prior (r^2)
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let m:=physicalCount D.p h+Wn D.p h
    let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let R:=fun j=>reduceAt ζ (j.cast e)
    let η:Fin m→ℝ:=fun j=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) R (j.cast e.symm)
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R)).map C
    let γ:=stdGaussian X
    let _P:=(μ.prod γ).prod γ
    let s:=fun z:State d (m+1)=>(pack z).1
    let x:=peek (Fin.last m) (d:=d)
    let δ:=(rho η)⁻¹
    let b:=observedColumn (spareCompletion η) (Fin.last m) (precisionGain p)
    let _zβ:=observedMark k p b C ∘ unpack ∘ two s x p δ
    let F:=lo (fun z:State d (m+1)=>z.1) (fun z j=>peek j.castSucc z) x η i (1/p) p
    let _table:=MeasurableSpace.comap F inferInstance
    (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (toLp 2)=
      densityLaw (stdGaussian (Joint X)) k →
    ∀(f:State d (m+1)→ℝ),Continuous f→(∀z,0<f z)→μ=densityLaw (vol d (m+1)) f→
    let _K:=fun q=>(fullKL prior' μ η q).toReal
    let O:=hi (fun t:State d (m+1)=>t.1) (fun t j=>peek j.castSucc t) x η p
      let Z:=observedMark k p b C ∘ unpack
      MemLp Z 2 ((μ.prod γ).map O) ∧
        (μ.prod γ)[momentum f (ldir η) ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ] Z ∘ O := by
  intro h ξ X prior r prior' Λ m e R η μ γ P s x δ b zβ F table lk f cf pf lf K
  exact (bundle D hd C ec hist step time g₁ g₂ ζ i hp k hk pk lk f cf pf lf).2

end
end ColdStartV13.V0903QuantitativeLiftedSource
#assert_standard_axioms ColdStartV13.V0903QuantitativeLiftedSource.actual

#assert_standard_axioms ColdStartV13.V0903QuantitativeLiftedSource.upper
