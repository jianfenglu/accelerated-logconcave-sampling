import ColdStartV13.VisitTerminalActualNoisyMomentumEndpoint
import ColdStartV13.VisitTerminalNativeImpulseEnvelope
import ColdStartV13.VisitTerminalOriginalTargetReference
import ColdStartV13.VisitTerminalOriginalScalarSizes

namespace ColdStartV13.VisitTerminalNoisyOriginalAnalytic
open Set Real Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum position)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitGeneralMixedNormalize (price)
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.GibbsCurvature
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory Gradient RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 950000

/-- Original analytic specialization of the one-noisy-row bound.
The target reference is the exact c=1/2 smoothed target, the fixed-N
Haar coefficient is furnished by the same old density and tape, and
the only outstanding numerical input is the literal same-law cap. -/
theorem actual {m d:ℕ}(C:Data d)(hd:0<d)
    (μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)
    (hf:ContDiff ℝ ω f)(hp:∀z,0<f z)(ht:TameRatio f 1)
    (e:ℕ→ℕ)(hr:∀k,∃D≥0,∀x,‖iteratedFDeriv ℝ k f x‖≤D*(1+‖x‖)^(e k)*f x)
    {B:ℝ}(hB:0≤B)(hfour:fourth μ f≤ENNReal.ofReal ((2:ℝ)^(C.L*B)))
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {I K:ℝ}(hI:0≤I)(hK:0≤K):
    let X:=Space d
    let r:=sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential (gibbs (scaledPotential C.U C.a)) r
    ∃(hJ:ContDiff ℝ 4 J),
    let n:=ncol η i
    let τ:=μ.prod (stdGaussian X)
    let χ:=(rho η)⁻¹^2
    let y:=fun z:State d (m+1)=>z.1
    let rows₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let S₁:=fun z:State d (m+1)=>peek (Fin.last m) z
    let U:=position f J
    let Z₀:=momentum f (ldir η)
    let F₀:=momentum f (act η-ldir η)
    let Hess:=hessianRoot J (hJ.of_le (by norm_num))
    let upper:=ColdStartV13.VisitTerminalTrueCurvaturePrice.upper μ y rows₀ S₁
    let HZ:=VisitTerminalTrueCurvaturePrice.marked y Hess Z₀
    let ν:=τ.prod (stdGaussian X)
    let S:=side (d:=d) n
    let R:=pair (d:=d) (act η) (ldir η)
    let P:=fun (h p:ℝ)=>
      let O:=fun q:Z m d×X=>(S q.1,VisitTerminalMarkedBayes.center (gain p) h (R q.1)+
        sqrt (var (gain p) χ p h) • q.2)
      (∫q,⟪ν[(fun q:Z m d×X=>U q.1.1)|MeasurableSpace.comap O inferInstance] q,
            ν[(fun q:Z m d×X=>Z₀ q.1.1)|MeasurableSpace.comap O inferInstance] q+(1+h) • ν[(fun q:Z m d×X=>F₀ q.1.1)|MeasurableSpace.comap O inferInstance] q⟫_ℝ ∂ν)
    let expSmall:=(2:ℝ)^(-4*(C.L:ℝ))
    let iStar:=expSmall*(1+I+K)
    let Jcost:=average C.L (fun p=>upper U η p+upper F₀ η p)+iStar
    let Kcost:=average C.L (upper HZ η)+iStar
    (∀p∈Icc (10:ℝ) (endPoint C.L+4),upper U η p+upper F₀ η p+2*upper HZ η p+
      3*C.a*upper F₀ η p+expSmall≤(2:ℝ)^(20*(C.L:ℝ))*(1+I+K)) →
    average C.L (fun p=>|P (1/p) p-P 0 p|) ≤
      (exp 2+2*((2*(4*price B C.L (1/8) (1/2))*exp 3)*(exp 2+1)))*
        (Jcost+sqrt (Jcost*Kcost)) := by
  intro X r J
  have hA:90≤C.A:=by have hA₀:=C.hA;omega
  have hS:=VisitTerminalOriginalScalarSizes.actual (A:=C.A) (ε:=C.eps) hA hd
  have hr₀:0<r:=by
    dsimp only [r]
    exact sqrt_pos.2 (by norm_num)
  have hr₁:r≤1:=by
    have hsq:r^2=1-(1/2:ℝ)^2:=sq_sqrt (by norm_num)
    nlinarith only [hsq,sq_nonneg (r-1)]
  obtain ⟨hJ,_,pJ,pDJ,jInt,jLip,jPSD,hH⟩:=
    VisitTerminalOriginalTargetReference.actual C.hk C.pars.1 C.hsc C.hU C.hlip C.x₀ C.hmode hr₀ hr₁
  obtain ⟨c,hc,hLaw,htg,hg,hEll,_⟩:=
    VisitTerminalNativeImpulseEnvelope.actual η i hη μ f hμ hf hp ht e hr
  choose D hD ell hEll using hEll
  refine ⟨hJ,?_⟩
  exact VisitTerminalActualNoisyMomentumEndpoint.actual μ hm f (hf.of_le (by simp)) hp hμ
    C.L hS.1 hB hfour hS.2.1 hS.2.2.1 η i hη hc J hJ pJ pDJ jPSD jInt jLip
    C.pars.1.le C.pars.2.1 (by linarith) hH hLaw hg htg ell
    (fun k=>⟨D k,hD k,hEll k⟩)
end
end ColdStartV13.VisitTerminalNoisyOriginalAnalytic
#print axioms ColdStartV13.VisitTerminalNoisyOriginalAnalytic.actual

