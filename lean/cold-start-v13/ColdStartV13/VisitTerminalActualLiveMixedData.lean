import ColdStartV13.VisitTerminalActualMixedUpperMarkedPinned
import ColdStartV13.VisitTerminalWindowCutFromMarkedData
namespace ColdStartV13.VisitTerminalActualLiveMixedData
open Set Real Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalFixedNPhysicalRead ColdStartV13.VisitTerminalActualCompactGain
open ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum position absolute)
open ColdStartV13.VisitTerminalOriginalSideOrder (order)
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_pos)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_continuous)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory Gradient RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2900000

open ColdStartV13.VisitTerminalOriginalMarks (pos raw)
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalRowLikelihood (post)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
open ColdStartV13.VisitGeneralMixedNormalize (price)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.VisitTerminalWindowTotalize (clip clip_eq)

/-- Exact same original N-frame pointwise signed identity, with all upper moments
carried by that very frame. No numerical comparison theorem is invoked here. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (hμ:μ=densityLaw (vol d (m+1)) f){B L₀:ℝ}(cap:fourth μ f≤ENNReal.ofReal ((2:ℝ)^(L₀*B)))
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    {h a v:ℝ}(hh:0<h)(hh₁:h≤1/10)(ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvp:h*(v+2)≤3/2)
    (J:Space d→ℝ)(hJ:ContDiff ℝ 4 J)(pJ:C1Poly J)(pDJ:C1Poly (fderiv ℝ J))
    (jPSD:∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    (jInt:Integrable (fun x=>exp (-J x)) volume){K₀:NNReal}(hJK:LipschitzWith K₀ (gradient J))
    {a₀:ℝ}(na:0≤a₀)(hK:∀y,‖hessianRoot J (hJ.of_le (by norm_num)) y‖≤sqrt a₀):
    let X:=Space d
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let K:=Space (rank d n)
    let A:=(bc m d).trans (physical n hn)
    let g:=fun z=>pairDensity f (A.symm z)*c
    let τ:=μ.prod (stdGaussian X)
    let χ:=(rho η)⁻¹^2
    let C:=fixedRead n (act η) (ldir η) hn χ h
    let gain₀:=scaledGain χ h
    let _H:=fun q (z:(X×K)×X)=>(z.1.1,gain₀ q • C z.1+sqrt (1-(gain₀ q)^2) • z.2)
    let y:=fun z:State d (m+1)=>z.1
    let rows₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let S₁:=fun z:State d (m+1)=>peek (Fin.last m) z
    let U:=position f J
    let Z₀:=momentum f (ldir η)
    let F₀:=momentum f (act η-ldir η)
    let Hess:=hessianRoot J (hJ.of_le (by norm_num))
    let upper:=ColdStartV13.VisitTerminalTrueCurvaturePrice.upper μ y rows₀ S₁
    τ.map A=densityLaw (((volume:Measure X).prod volume).prod volume) g →
    ContDiff ℝ ω g → TameRatio g 1 →
    ∀ell:ℕ→ℕ,(∀k,∃D≥0,∀z,‖iteratedFDeriv ℝ k g z‖≤D*(1+‖z‖)^(ell k)*g z) →
    let S:=side (d:=d) n
    let R:=pair (d:=d) (act η) (ldir η)
    let κ:=condDistrib id S τ
    let refLaw:=(τ.map S).prod (volume:Measure X)
    let u:=fun (j:Fin d) (z:Z m d)=>pos f (std j) (fun y=>fderiv ℝ J y (std j)) z.1
    let z:=fun (j:Fin d) (x:Z m d)=>raw f (ldir η) (std j) x.1
    let w:=fun (j:Fin d) (x:Z m d)=>raw f (act η-ldir η) (std j) x.1
    let Q:=fun p:ℝ=>
      let b:=gain p
      let D:=fun q:(X×X)×X=>dens (κ q.1) R b χ p h q.2
      let post₀:=fun (G:Z m d→ℝ)(q:(X×X)×X)=>post (κ q.1) R b χ p h q.2 G
      if h<1/p then
        |(∫q,∑j:Fin d,D q*VisitTerminalPairVariation.price (κ q.1) R b χ p h q.2 (u j) (z j) (w j) ∂refLaw)-
         (∫q,∑j:Fin d,D q*(post₀ (u j) q*post₀ (w j) q) ∂refLaw)|
      else 0
    ∃(P:Measure X)(D:X→Frame (Fin d) (Fin d))(high:Kernel X (X×X)),
      IsProbabilityMeasure P ∧ IsMarkovKernel high ∧
      (∀N,high N=(D N).μ) ∧ (∀N,Regular (D N) a v (1/8) (1/2)) ∧
      Measurable (fun q:X×ℝ=>time (D q.1).gain v q.2) ∧
      Measurable (fun q:(X×ℝ)×(X×X)=>(D q.1.1).pay v q.1.2 q.2) ∧
      let F₂:=fun q:X×(X×X)=>‖(D q.1).ψ q.2‖^2
      let U₂:=fun q:X×(X×X)=>‖(D q.1).pos v q.2‖^2
      let W₂:=fun q:X×(X×X)=>‖(D q.1).weighted v q.2‖^2
      let Z₄:=fun q:X×(X×X)=>‖(D q.1).pos v q.2-gradient (D q.1).J q.2.1‖^4
      Integrable F₂ (P ⊗ₘ high) ∧ Integrable U₂ (P ⊗ₘ high) ∧ Integrable W₂ (P ⊗ₘ high) ∧
      Integrable Z₄ (P ⊗ₘ high) ∧ (∫z,Z₄ z ∂P ⊗ₘ high)≤(2:ℝ)^(L₀*B) ∧
      (∫z,F₂ z ∂P ⊗ₘ high)≤upper F₀ η (v+2) ∧
      (∫z,U₂ z+W₂ z ∂P ⊗ₘ high)≤upper U η (v+2)+
        2*upper (VisitTerminalTrueCurvaturePrice.marked y Hess Z₀) η (v+2)+3*a₀*upper F₀ η (v+2) ∧
      (∀p∈Icc a (a+1),Q p=if h<1/p then |∫N,(D N).E v p ∂P| else 0):=by
  intro X n hn K A g τ χ C gain₀ H y rows₀ S₁ U Z₀ F₀ Hess upper hLaw hg ht ell hEll S R κ refLaw u z w Q
  have bCap:0≤(2:ℝ)^(L₀*B):=by positivity
  have h4:fourth μ f≠⊤:=(cap.trans_lt ENNReal.ofReal_lt_top).ne
  have hRel:Relative g g:=by
    intro k
    obtain ⟨D,hD,HH⟩:=hEll k
    exact ⟨D,hD,ell k,HH⟩
  obtain ⟨F,P,ρ,D,hF,hFR,Pprob,Rmark,eP,hρ,hFrame,hRead,hMark,mTime,mPay,mU,mF,
    iF,iU,iW,i4,b4,bF,bG⟩:=VisitTerminalActualMixedUpperMarkedPinned.actual μ hm f hf hf₀ hμ bCap cap
      η i hη hc hh.le hh₁ ha hv hvp J hJ pJ pDJ jPSD jInt hJK na hK hLaw hg ht ell hEll
  let _:IsMarkovKernel ρ:=Rmark
  let γ:=stdGaussian X
  let high:=fun p=>(ρ.prod (Kernel.const X γ)).map (H p)
  have mH:Measurable (H v):=by
    change Measurable (fun z:(X×K)×X=>(z.1.1,gain₀ v • C z.1+sqrt (1-(gain₀ v)^2) • z.2))
    exact (measurable_fst.comp measurable_fst).prodMk
      (((C.continuous.measurable.comp measurable_fst).const_smul (gain₀ v)).add
        (measurable_snd.const_smul (sqrt (1-(gain₀ v)^2))))
  have pr:∀N,Regular (D N) a v (1/8) (1/2):=fun N=>(hFrame N).1
  refine ⟨P,D,high v,Pprob,Kernel.IsMarkovKernel.map _ mH,(fun N=>(hFrame N).2.1.symm),
    pr,mTime,mPay,iF,iU,iW,i4,b4,bF,bG,?_⟩
  apply VisitTerminalWindowCutFromMarkedData.actual μ hm f hf hf₀ hμ h4 η i hη hc hh hh₁ ha hv hvp
    J (hJ.of_le (by norm_num)) hJK hLaw hg ht hRel F hF hFR P ρ D eP hρ
  · intro N
    obtain ⟨reg,law,_,clock,id,_,_,lo,_,analytic⟩:=hFrame N
    exact ⟨reg,law,clock,id,lo,fun p hp=>⟨(analytic p hp).1,(analytic p hp).2.1.of_le (by norm_num)⟩⟩
  · exact hRead
  · exact hMark
  · exact mPay
  · exact mU
  · exact mF
end
end ColdStartV13.VisitTerminalActualLiveMixedData
#print axioms ColdStartV13.VisitTerminalActualLiveMixedData.actual
