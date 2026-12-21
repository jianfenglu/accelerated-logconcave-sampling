import ColdStartV13.VisitTerminalNoisyOriginalAnalytic

namespace ColdStartV13.VisitTerminalOriginalNoisyEndpointStatement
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

/-- The original h-endpoint difference and p-average, with the same
physical conditional pairing and its literal two-mark plus curvature
budget. Keeping the proposition named avoids copying its integrations
into every terminal actual-law consumer. -/
@[irreducible] def Bound {m d:ℕ} (C:Data d) (μ:Measure (State d (m+1)))
    (f:State d (m+1)→ℝ) (η:Fin m→ℝ) (i:Fin m) (B I K:ℝ)
    (J:Space d→ℝ) (hJ:ContDiff ℝ 4 J) : Prop :=
  let X:=Space d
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
    (∫q,inner ℝ (ν[(fun q:Z m d×X=>U q.1.1)|MeasurableSpace.comap O inferInstance] q)
          (ν[(fun q:Z m d×X=>Z₀ q.1.1)|MeasurableSpace.comap O inferInstance] q+(1+h) •
            ν[(fun q:Z m d×X=>F₀ q.1.1)|MeasurableSpace.comap O inferInstance] q) ∂ν)
  let expSmall:=(2:ℝ)^(-4*(C.L:ℝ))
  let iStar:=expSmall*(1+I+K)
  let Jcost:=average C.L (fun p=>upper U η p+upper F₀ η p)+iStar
  let Kcost:=average C.L (upper HZ η)+iStar
  average C.L (fun p=>|P (1/p) p-P 0 p|) ≤
    (exp 2+2*((2*(4*price B C.L (1/8) (1/2))*exp 3)*(exp 2+1)))*
      (Jcost+sqrt (Jcost*Kcost))

theorem ofPrice {m d:ℕ}(C:Data d)(hd:0<d)
    (μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)
    (hf:ContDiff ℝ ω f)(hp:∀z,0<f z)(ht:TameRatio f 1)
    (e:ℕ→ℕ)(hr:∀k,∃D≥0,∀x,‖iteratedFDeriv ℝ k f x‖≤D*(1+‖x‖)^(e k)*f x)
    {B:ℝ}(hB:0≤B)(hfour:fourth μ f≤ENNReal.ofReal ((2:ℝ)^(C.L*B)))
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {I K:ℝ}(hI:0≤I)(hK:0≤K):
    let r:=sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential (gibbs (scaledPotential C.U C.a)) r
    ∃(hJ:ContDiff ℝ 4 J),
    let y:=fun z:State d (m+1)=>z.1
    let rows₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let S₁:=fun z:State d (m+1)=>peek (Fin.last m) z
    let U:=position f J
    let Z₀:=momentum f (ldir η)
    let F₀:=momentum f (act η-ldir η)
    let HZ:=VisitTerminalTrueCurvaturePrice.marked y (hessianRoot J (hJ.of_le (by norm_num))) Z₀
    let upper:=VisitTerminalTrueCurvaturePrice.upper μ y rows₀ S₁
    (∀p∈Icc (10:ℝ) (endPoint C.L+4),upper U η p+upper F₀ η p+2*upper HZ η p+
      3*C.a*upper F₀ η p+(2:ℝ)^(-4*(C.L:ℝ))≤(2:ℝ)^(20*(C.L:ℝ))*(1+I+K)) →
    Bound C μ f η i B I K J hJ := by
  simpa only [Bound] using
    (VisitTerminalNoisyOriginalAnalytic.actual C hd μ hm f hμ hf hp ht e hr hB hfour η i hη hI hK)
end
end ColdStartV13.VisitTerminalOriginalNoisyEndpointStatement
#print axioms ColdStartV13.VisitTerminalOriginalNoisyEndpointStatement.ofPrice
