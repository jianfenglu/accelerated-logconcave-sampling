import ColdStartV13.VisitTerminalActualLiveMixedData
import ColdStartV13.VisitTerminalLiveSignedMixedWindow
namespace ColdStartV13.VisitTerminalActualLiveMixedWindow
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

/-- Actual one-row mixed cutoff price using the native common frame. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (hμ:μ=densityLaw (vol d (m+1)) f){B L₀:ℝ}(hB:0≤B)(hL₀:1≤L₀)(cap:fourth μ f≤ENNReal.ofReal ((2:ℝ)^(L₀*B)))(hd:0<dimension (Fin d))(hdl:log (dimension (Fin d))≤L₀)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    {h a v:ℝ}(hh:0<h)(hh₁:h≤1/10)(ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvp:h*(v+2)≤3/2)(hvl:v≤100*L₀+13)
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
    IntegrableOn Q (Icc a (a+1)) ∧
    (∫p in Icc a (a+1),Q p)≤4*price B L₀ (1/8) (1/2)*sqrt (upper F₀ η (v+2))*
      sqrt (upper U η (v+2)+2*upper (VisitTerminalTrueCurvaturePrice.marked y Hess Z₀) η (v+2)+
        3*a₀*upper F₀ η (v+2)+(2:ℝ)^(-4*L₀)):=by
  intro X n hn K A g τ χ C gain₀ H y rows₀ S₁ U Z₀ F₀ Hess upper hLaw hg ht ell hEll S R κ refLaw u z w Q
  obtain ⟨P,D,high,prob,mark,hHigh,hReg,mTime,mPay,iF,iU,iW,i4,b4,bF,bG,eQ⟩:=
    VisitTerminalActualLiveMixedData.actual μ hm f hf hf₀ hμ cap η i hη hc hh hh₁ ha hv hvp
      J hJ pJ pDJ jPSD jInt hJK na hK hLaw hg ht ell hEll
  let _:IsProbabilityMeasure P:=prob
  let _:IsMarkovKernel high:=mark
  exact VisitTerminalLiveSignedMixedWindow.actual (N:=X) (I:=Fin d) P D high hHigh
    (C:=B) (L:=L₀) (h:=h) (A:=upper F₀ η (v+2))
    (B:=upper U η (v+2)+2*upper (VisitTerminalTrueCurvaturePrice.marked y Hess Z₀) η (v+2)+
      3*a₀*upper F₀ η (v+2)) ha hv hB hL₀ hd hdl hvl hReg Q mTime mPay iF iU iW i4 b4 bF bG eQ
end
end ColdStartV13.VisitTerminalActualLiveMixedWindow
#print axioms ColdStartV13.VisitTerminalActualLiveMixedWindow.actual
