import ColdStartV13.VisitTerminalActualFixedHWholeSigned
import ColdStartV13.VisitTerminalOriginalDirectFibreMoment
import ColdStartV13.VisitTerminalDirectRawBasisLaw
import ColdStartV13.VisitTerminalNativeSameLowerRead
namespace ColdStartV13.VisitTerminalActualNativeWindowPoint
open Set Filter Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalFixedNPhysicalRead ColdStartV13.VisitTerminalActualCompactGain
open ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitTerminalNativeConservativeMass (mass)
open ColdStartV13.VisitTerminalPaidField (observation)
open ColdStartV13.VisitTerminalOriginalMarks (pos)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.VisitTerminalOriginalSideOrder (order)
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_pos)
open ColdStartV13.VisitPositionMixedScore (posScore)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory RealInnerProductSpace Gradient
noncomputable section
set_option maxHeartbeats 1650000

open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitTerminalWindowTotalize (clip)

open ColdStartV13.VisitTerminalWindowTotalize (same_gain)
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    {h a v p:ℝ}(hp₀:10≤p)(hh:h∈Ioo 0 (1/p))(hh₁:h≤1/10)(hw:h*(p+2)≤3/2)
    (ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hp:p∈Icc a (a+1))
    (J:Space d→ℝ)(hJ:ContDiff ℝ 2 J){lJ:NNReal}(hJK:LipschitzWith lJ (gradient J))
    (D:Space d→Frame (Fin d) (Fin d)):
    let X:=Space d
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let K:=Space (rank d n)
    let A:=(bc m d).trans (physical n hn)
    let g:=fun z=>pairDensity f (A.symm z)*c
    let γ:=stdGaussian X
    let τ:=μ.prod γ
    let ν:=τ.prod γ
    let χ:=(rho η)⁻¹^2
    let b:=gain p
    let e:=act η
    let l:=ldir η
    let R:=pair (d:=d) e l
    let S:=side (d:=d) n
    let κ:=condDistrib id S τ
    let W:=VisitTerminalFixedNReadDirection.read (d:=d) n e hn
    let E:=VisitTerminalFixedNReadDirection.read (d:=d) n (e-l) hn
    let _r:=fun (N:X)(k:K)=>(W (N,k),E (N,k))
    let O:=fun z:Z m d×X=>(S z.1,VisitTerminalMarkedBayes.center b h (R z.1)+sqrt (var b χ p h) • z.2)
    let B:=fun z:Z m d×X=>momentum f (e-l) z.1.1
    let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
    let A₁:=((order:((X×X)×K)→X×(X×K)) ∘ A)
    let P:=(τ.map A₁).fst
    let mN:=fun N:X=>∫z:X×K,g₀ (N,z) ∂((volume:Measure X).prod (volume:Measure K))
    let gN:=fun N z=>g₀ (N,z)/mN N
    let _prior:=fun N y=>densityLaw (volume:Measure K) (fun k=>gN N (y,k)/(∫u:K,gN N (y,u)))
    let s:=scaledGain χ h p
    let C:=fixedRead (d:=d) n e l hn χ h
    let T:=(chart C s).symm
    let den:=fun N (z:X×X)=>∫k:K,pairDensity (gN N) (T (z,k))
    let z₀:=log (HeatEquation.prefactor X (1-s^2)/(HeatEquation.prefactor X 1)^2)
    let L:=fun N (z:X×X)=>log (den N z)+J z.1+‖z.2‖^2/2+z₀
    let φ:=fun z:(X×X)×X=>(D z.1.2).φ p (z.1.1,z.2)
    let U:=fun q (z:Z m d)=>pos f q (fun y=>fderiv ℝ J y q) z.1
    τ.map A=densityLaw (((volume:Measure X).prod volume).prod volume) g →
    ContDiff ℝ ω g → TameRatio g 1 → Relative g g →
    ∀(F:((X×X)×K)→X)(_ : ContDiff ℝ ∞ F)(_ : Relative (fun z=>g z • F z) g)
      (ρ:Kernel X (X×K)) [IsMarkovKernel ρ],τ.map A₁=P ⊗ₘ ρ →
    (∀N,(D N).N=(fun _=>ContinuousLinearMap.id ℝ X)) →
    (∀N,(D N).lo v p=L N) →
    (∀N z,0<den N z) → (∀N,ContDiff ℝ 2 (L N)) →
    (∀N,Differentiable ℝ ((D N).φ p)) → Measurable φ →
    ν[B|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (φ ∘ O) →
    (∀N,Regular (D N) a v (1/8) (1/2)) →
    (∀N,(D N).gain=VisitTerminalWindowTotalize.gain (scaledGain χ h) a v) →
    (∀N,(D N).μ=((ρ N).prod γ).map (fun z:(X×K)×X=>
      (z.1.1,scaledGain χ h v • C z.1+sqrt (1-(scaledGain χ h v)^2) • z.2))) →
    (∀N,Measurable ((D N).pay v p)) →
    let obs:=fun z:Z m d×X=>((O z).1.2,((O z).1.1,(O z).2))
    let high:=fun p (z:(X×K)×X)=>(z.1.1,scaledGain χ h p • C z.1+
      sqrt (1-(scaledGain χ h p)^2) • z.2)
    ν.map obs=P ⊗ₘ ((ρ.prod (Kernel.const X γ)).map (high p)) →
    Measurable (fun z:X×(X×X)=>posScore (L z.1) z.2) →
    Measurable (fun z:X×(X×X)=>(D z.1).φ p z.2) →
    let V₀:=(τ.map S).prod (volume:Measure X)
    let _raw:=fun (j:Fin d) (z:(X×X)×X)=>b⁻¹*deriv (fun t:ℝ=>mass (κ z.1) R (U (std j)) b χ p t z.2*
      (⟪std j,z.2⟫_ℝ+normal (κ z.1) R b χ p t (std j) z.2)) h
    let z:=fun (j:Fin d)(q:Z m d)=>VisitTerminalOriginalMarks.raw f l (std j) q.1
    let w:=fun (j:Fin d)(q:Z m d)=>VisitTerminalOriginalMarks.raw f (e-l) (std j) q.1
    let d₀:=fun q:(X×X)×X=>VisitTerminalPairedRow.dens (κ q.1) R b χ p h q.2
    let post₀:=fun (F:Z m d→ℝ)(q:(X×X)×X)=>VisitTerminalRowLikelihood.post (κ q.1) R b χ p h q.2 F
    (∫q,∑j:Fin d,d₀ q*VisitTerminalPairVariation.price (κ q.1) R b χ p h q.2
        (U (std j)) (z j) (w j) ∂V₀)-
      (∫q,∑j:Fin d,d₀ q*(post₀ (U (std j)) q*post₀ (w j) q) ∂V₀)=
      ∫N,(D N).E v p ∂P:=by
  intro X n hn K A g γ τ ν χ b e l R S κ W E r O B g₀ A₁ P mN gN prior s C T den z₀ L φ U
    hLaw hg ht hRel F hF hFR ρ hMark hρ hId hL hDen cL cφ mφ eφ hReg hGain hHigh hPay obs high
    hObs mU mφ' V₀ raw z w d₀ post₀
  have mA₁:Measurable A₁:=order.continuous.measurable.comp A.continuous.measurable
  let _:IsProbabilityMeasure (τ.map A₁):=(Measure.isProbabilityMeasure_map_iff mA₁.aemeasurable).2 inferInstance
  let _:IsProbabilityMeasure P:=inferInstanceAs (IsProbabilityMeasure (τ.map A₁).fst)
  let K₀:Kernel X (X×X):=(ρ.prod (Kernel.const X γ)).map (high p)
  have mHigh:Measurable (high p):=by
    change Measurable (fun z:(X×K)×X=>(z.1.1,s • C z.1+sqrt (1-s^2) • z.2))
    exact (measurable_fst.comp measurable_fst).prodMk
      (((C.continuous.measurable.comp measurable_fst).const_smul s).add
        (measurable_snd.const_smul (sqrt (1-s^2))))
  let _:IsMarkovKernel K₀:=Kernel.IsMarkovKernel.map _ mHigh
  have hObs₀:ν.map obs=P ⊗ₘ K₀:=hObs
  have hv₀:v∈Icc a v:=⟨by linarith [hv.1],le_rfl⟩
  have hpv:p∈Icc a v:=⟨hp.1,by linarith [hp.2,hv.1]⟩
  have hLow(N:X):K₀ N=retainedLower (D N).μ (time (D N).gain v p):=by
    rw [show K₀=(ρ.prod (Kernel.const X γ)).map (high p) from rfl,
      Kernel.map_apply _ mHigh,Kernel.prod_apply,Kernel.const_apply]
    have gV:(D N).gain v=scaledGain χ h v:=by rw [hGain,same_gain _ hv₀]
    have gP:(D N).gain p=scaledGain χ h p:=by rw [hGain,same_gain _ hpv]
    have gV₁:(D N).gain v≤1:=by
      by_contra! H
      have hs:1≤(D N).gain v^2:=one_le_pow₀ H.le
      have h:=((hReg N).chart.bounds hv₀).1
      linarith
    exact (VisitTerminalNativeSameLowerRead.actual (ρ N) C (D N) (scaledGain χ h) (hReg N) hp
      gV gP gV₁ (hHigh N)).symm
  have dL(N:X):Differentiable ℝ (L N):=(cL N).differentiable (by norm_num)
  have ep:ν[B|MeasurableSpace.comap O inferInstance]=ᵐ[ν]
      ((fun x:X×(X×X)=>(D x.1).φ p x.2) ∘ obs):=eφ
  have dr:=VisitTerminalOriginalDirectFibreMoment.actual μ hm f hμ hf hf₀ h4 η i hη hc hh.1.le hh₁ hp₀ hw
    J hJ hJK P K₀ D hLaw hg ht hRel hL hDen dL mU mφ' hObs₀ hLow ep
  have whole:=VisitTerminalActualFixedHWholeSigned.actual μ hm f hμ hf hf₀ h4 η i hη hc hp₀ hh hh₁ hw
    ha hv hp J hJ hJK D hLaw hg ht hRel F hF hFR ρ hρ hId hL hDen cL cφ mφ eφ hReg hGain hHigh hPay dr.1
  let src:=fun (j:Fin d)(q:(X×X)×X)=>d₀ q*VisitTerminalPairVariation.price (κ q.1) R b χ p h q.2
    (U (std j)) (z j) (w j)
  have eq(j:Fin d):raw j=ᵐ[V₀] src j:=
    (VisitTerminalOriginalFixedHCarrier.actual μ hm f hμ hf hf₀ h4 η i hη J hJK hp₀ hh (std j)).2.2
  have srcEq:(∫q,∑j:Fin d,src j q ∂V₀)=∫q,∑j:Fin d,raw j q ∂V₀:=by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.2 eq] with q hq
    exact Finset.sum_congr rfl (fun j _=>(hq j).symm)
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  have hv₁:0<var b χ p h:=mul_pos (sq_pos_of_pos (VisitTerminalJointFactor.gain_pos (by linarith)))
    (VisitTerminalJointFactor.usable hχ hχ' hh.1.le hh₁ hp₀ hw)
  obtain ⟨phase,_,_,cU,u4⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 J hJK
  let U₀:=fun q:Z m d=>VisitTerminalOriginalPhaseVectors.position f J q.1
  let F₀:=fun q:Z m d=>momentum f (e-l) q.1
  have uM:Measurable U₀:=cU.measurable.comp measurable_fst
  have fM:Measurable F₀:=(phase (e-l)).1.measurable.comp measurable_fst
  have u2:MemLp U₀ 2 τ:=(u4.mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).comp_fst γ
  have f2:MemLp F₀ 2 τ:=(((phase (e-l)).2).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).comp_fst γ
  have rawDir:=VisitTerminalDirectRawBasisLaw.actual τ S S.continuous.measurable R R.continuous.measurable
    hv₁ (std (I:=Fin d)) U₀ F₀ uM fM u2 f2
  have uB(j:Fin d)(x:Z m d):⟪U₀ x,std j⟫_ℝ=U (std j) x:=by
    dsimp only [U₀,U]
    rw [VisitTerminalOriginalPhaseVectors.position_test]
    have eq(y:X):⟪gradient J y,std j⟫_ℝ=fderiv ℝ J y (std j):=toDual_symm_apply
    simp only [eq]
  have wB(j:Fin d)(x:Z m d):⟪F₀ x,std j⟫_ℝ=w j x:=
    VisitTerminalOriginalPhaseVectors.momentum_test f (e-l) x.1 (std j)
  let U₁:=fun q:Z m d×X=>VisitTerminalOriginalPhaseVectors.position f J q.1.1
  let cov:=∫q,⟪ν[U₁|MeasurableSpace.comap O inferInstance] q,
                   ν[B|MeasurableSpace.comap O inferInstance] q⟫_ℝ ∂ν
  have eU₀:U₀ ∘ (Prod.fst:Z m d×X→Z m d)=U₁:=rfl
  have eF₀:F₀ ∘ (Prod.fst:Z m d×X→Z m d)=B:=rfl
  have rawDir':(∫q,∑j:Fin d,d₀ q*(post₀ (U (std j)) q*post₀ (w j) q) ∂V₀)=
      ∫q,⟪ν[U₀ ∘ Prod.fst|MeasurableSpace.comap O inferInstance] q,
        ν[F₀ ∘ Prod.fst|MeasurableSpace.comap O inferInstance] q⟫_ℝ ∂ν:=by
    simpa only [uB,wB,Function.comp_apply] using rawDir
  have dirEq:(∫q,∑j:Fin d,d₀ q*(post₀ (U (std j)) q*post₀ (w j) q) ∂V₀)=cov:=by
    rw [eU₀,eF₀] at rawDir'
    exact rawDir'
  let direct:=fun N=>∫q,⟪posScore ((D N).lo v p) q,(D N).φ p q⟫_ℝ
    ∂retainedLower (D N).μ (time (D N).gain v p)
  have dirCov:(∫N,direct N ∂P)=cov:=dr.2
  have wholeEq:(∫q,∑j:Fin d,raw j q ∂V₀)=(∫N,direct N ∂P)+∫N,(D N).E v p ∂P:=whole.2
  change (∫q,∑j:Fin d,src j q ∂V₀)-_=_
  rw [srcEq,wholeEq,dirEq,←dirCov,add_sub_cancel_left]
end
end ColdStartV13.VisitTerminalActualNativeWindowPoint
#print axioms ColdStartV13.VisitTerminalActualNativeWindowPoint.actual
