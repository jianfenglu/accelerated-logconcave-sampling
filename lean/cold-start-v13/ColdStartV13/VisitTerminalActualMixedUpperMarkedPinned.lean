import ColdStartV13.VisitTerminalActualMixedUpperPinned
import ColdStartV13.VisitTerminalNativeJointFrameFields
namespace ColdStartV13.VisitTerminalActualMixedUpperMarkedPinned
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
set_option maxHeartbeats 1250000

open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitTerminalWindowTotalize (clip clip_eq)

/-- Construct the original quantitative high frame with its measured
score, payoff and mark fields and its *same exact* low conditional
mark, now stated directly in that frame's φ rather than as a re-expanded
normalized quotient. The witness and numerical proof remain original. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (hμ:μ=densityLaw (vol d (m+1)) f){Q:ℝ}(hQ:0≤Q)(cap:fourth μ f≤ENNReal.ofReal Q)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    {h a v:ℝ}(hh:0≤h)(hh₁:h≤1/10)(ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvp:h*(v+2)≤3/2)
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
    let H:=fun q (z:(X×K)×X)=>(z.1.1,gain₀ q • C z.1+sqrt (1-(gain₀ q)^2) • z.2)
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
    ∃(F:(X×X)×K→X)(P:Measure X)(ρ:Kernel X (X×K))(D:X→Frame (Fin d) (Fin d)),
      ContDiff ℝ ∞ F ∧ Relative (fun z=>g z • F z) g ∧
      IsProbabilityMeasure P ∧ IsMarkovKernel ρ ∧
      P=(τ.map ((order:((X×X)×K)→X×(X×K)) ∘ A)).fst ∧
      (τ.map ((order:((X×X)×K)→X×(X×K)) ∘ A))=P ⊗ₘ ρ ∧
      let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
      let F':=F ∘ (order.symm:X×(X×K)→(X×X)×K)
      let W:=fun N:X=>∫z:X×K,g₀ (N,z) ∂((volume:Measure X).prod (volume:Measure K))
      let pN:=fun N z=>g₀ (N,z)/W N
      let T:=fun q=>(chart C (gain₀ q)).symm
      let mass:=fun N q (z:X×X)=>∫k:K,pairDensity (pN N) (T q (z,k))
      let phi:=fun N q (z:X×X)=>(mass N q z)⁻¹ •
        (∫k:K,pairDensity (pN N) (T q (z,k)) • F' (N,(T q (z,k)).1))
      let L:=fun N q (z:X×X)=>log (mass N q z)+J z.1+‖z.2‖^2/2+
        log (HeatEquation.prefactor X (1-(gain₀ q)^2)/(HeatEquation.prefactor X 1)^2)
      let γ:=stdGaussian X
      let ν:=τ.prod γ
      let O:=fun p (z:Z m d×X)=>(side (d:=d) n z.1,VisitTerminalMarkedBayes.center (gain p) h
        (pair (d:=d) (act η) (ldir η) z.1)+sqrt (var (gain p) χ p h) • z.2)
      let high:=fun p=>(ρ.prod (Kernel.const X γ)).map (H p)
      (∀x,Regular (D x) a v (1/8) (1/2) ∧ (D x).μ=high v x ∧
        (D x).J=J ∧ (D x).gain=VisitTerminalWindowTotalize.gain gain₀ a v ∧
        (D x).N=(fun _=>ContinuousLinearMap.id ℝ X) ∧
        (D x).ψ=phi x v ∧ (D x).φ=phi x ∘ VisitTerminalWindowTotalize.clip a v ∧
        (∀q,(D x).lo v q=L x (VisitTerminalWindowTotalize.clip a v q)) ∧
        Function.uncurry ((D x).upper v)=L x v ∧
        (∀p∈Icc a v,(∀z,0<mass x p z) ∧ ContDiff ℝ 4 (L x p) ∧ ContDiff ℝ ∞ (phi x p))) ∧
      (∀p∈Icc a v,ν.map (fun z=>((O p z).1.2,((O p z).1.1,(O p z).2)))=P ⊗ₘ high p) ∧
      (∀p∈Icc a v,ν[(fun z:Z m d×X=>F₀ z.1.1)|MeasurableSpace.comap (O p) inferInstance]=ᵐ[ν]
        (fun z=>(D (O p z).1.2).φ p ((O p z).1.1,(O p z).2))) ∧
      Measurable (fun q:X×ℝ=>time (D q.1).gain v q.2) ∧
      Measurable (fun q:(X×ℝ)×(X×X)=>(D q.1.1).pay v q.1.2 q.2) ∧
      Measurable (fun q:(X×ℝ)×(X×X)=>posScore ((D q.1.1).lo v q.1.2) q.2) ∧
      Measurable (fun q:(X×ℝ)×(X×X)=>(D q.1.1).φ q.1.2 q.2) ∧
      let high:=high v
      let u:=fun z:X×(X×X)=>‖(D z.1).pos v z.2‖^2
      let w:=fun z:X×(X×X)=>‖(D z.1).weighted v z.2‖^2
      let f₂:=fun z:X×(X×X)=>‖(D z.1).ψ z.2‖^2
      let a₄:=fun z:X×(X×X)=>‖(D z.1).pos v z.2-gradient (D z.1).J z.2.1‖^4
      Integrable f₂ (P ⊗ₘ high) ∧ Integrable u (P ⊗ₘ high) ∧ Integrable w (P ⊗ₘ high) ∧
      Integrable a₄ (P ⊗ₘ high) ∧ (∫z,a₄ z ∂P ⊗ₘ high)≤Q ∧
      (∫z,f₂ z ∂P ⊗ₘ high)≤upper F₀ η (v+2) ∧
      (∫z,u z+w z ∂P ⊗ₘ high)≤upper U η (v+2)+
        2*upper (ColdStartV13.VisitTerminalTrueCurvaturePrice.marked y Hess Z₀) η (v+2)+3*a₀*upper F₀ η (v+2):=by
  intro X n hn K A g τ χ C gain₀ H y rows₀ S₁ U Z₀ F₀ Hess upper hLaw hg ht ell hEll
  obtain ⟨F,P,ρ,D,hF,hFR,prob,mark,eP,eLaw,hFrame,hRead,hMark,iF,iU,iW,iZ,bZ,bF,bG⟩:=
    VisitTerminalActualMixedUpperPinned.actual μ hm f hf hf₀ hμ hQ cap η i hη hc hh hh₁ ha hv hvp
      J hJ pJ pDJ jPSD jInt hJK na hK hLaw hg ht ell hEll
  let E:=(order:((X×X)×K)≃L[ℝ]X×(X×K)).symm
  let g₀:=g ∘ E
  let F':=F ∘ E
  have hav:a≤v:=by linarith [hv.1]
  have mGain:Measurable gain₀:=by
    change Measurable (fun p:ℝ=>sqrt (1+χ*h^2)*sqrt (p/(1+p)))
    fun_prop
  have hdGain(N:X):(D N).gain=VisitTerminalWindowTotalize.gain gain₀ a v:=(hFrame N).2.2.2.1
  have hNd(N:X):(D N).N=(fun _=>ContinuousLinearMap.id ℝ X):=(hFrame N).2.2.2.2.1
  let W:=fun N:X=>∫z:X×K,g₀ (N,z) ∂((volume:Measure X).prod (volume:Measure K))
  let pN:=fun N z=>g₀ (N,z)/W N
  let T:=fun q=>(chart C (gain₀ q)).symm
  let M:=fun N q (z:X×X)=>∫k:K,pairDensity (pN N) (T q (z,k))
  let φ:=fun N q (z:X×X)=>(M N q z)⁻¹ •
    (∫k:K,pairDensity (pN N) (T q (z,k)) • F' (N,(T q (z,k)).1))
  let L:=fun N q (z:X×X)=>log (M N q z)+J z.1+‖z.2‖^2/2+
    log (HeatEquation.prefactor X (1-(gain₀ q)^2)/(HeatEquation.prefactor X 1)^2)
  have dφ(N:X):(D N).φ=φ N ∘ clip a v:=(hFrame N).2.2.2.2.2.2.1
  have dL(N:X)(p:ℝ):(D N).lo v p=L N (clip a v p):=(hFrame N).2.2.2.2.2.2.2.1 p
  have cL(N:X)(p:ℝ)(hp:p∈Icc a v):ContDiff ℝ 4 (L N p) ∧ ContDiff ℝ ∞ (φ N p):=
    ((hFrame N).2.2.2.2.2.2.2.2.2 p hp).2
  obtain ⟨mt,mPay,mPos,mMark⟩:=VisitTerminalNativeJointFrameFields.actual g₀
    (hg.continuous.measurable.comp E.continuous.measurable) F'
    (hF.continuous.measurable.comp E.continuous.measurable) C gain₀ mGain J hJ.continuous.measurable
    hav cL D hdGain hNd dφ dL
  refine ⟨F,P,ρ,D,hF,hFR,prob,mark,eP,eLaw,hFrame,hRead,?_,mt,mPay,mPos,mMark,iF,iU,iW,iZ,bZ,bF,bG⟩
  intro p hp
  refine (hMark p hp).trans (ae_of_all _ (fun q=>?_))
  let N:= (side (d:=d) n q.1).2
  let r:=((side (d:=d) n q.1).1,VisitTerminalMarkedBayes.center (gain p) h
      (pair (d:=d) (act η) (ldir η) q.1)+sqrt (var (gain p) χ p h) • q.2)
  change φ N p r=(D N).φ p r
  have e:(D N).φ p=φ N p:=(congrFun (dφ N) p).trans (congrArg (φ N) (clip_eq hp))
  exact (congrFun e r).symm
end
end ColdStartV13.VisitTerminalActualMixedUpperMarkedPinned
#print axioms ColdStartV13.VisitTerminalActualMixedUpperMarkedPinned.actual
