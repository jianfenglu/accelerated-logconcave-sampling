import ColdStartV13.VisitTerminalActualWindowPointCanonical
import ColdStartV13.VisitTerminalWindowMeasuredSlice
namespace ColdStartV13.VisitTerminalWindowCutFromMarkedData
open Set Real Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalFixedNPhysicalRead ColdStartV13.VisitTerminalActualCompactGain
open ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.VisitTerminalOriginalSideOrder (order)
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitPositionMixedScore (posScore)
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
open ColdStartV13.VisitTerminalWindowTotalize (clip clip_eq)

/-- Exact physical signed window identity given a single named original
frame with the literal pushed laws and original projected mark. No numerical
upper-window price is assumed or used. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (hμ:μ=densityLaw (vol d (m+1)) f)(h4:fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    {h a v:ℝ}(hh:0<h)(hh₁:h≤1/10)(ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvp:h*(v+2)≤3/2)
    (J:Space d→ℝ)(hJ:ContDiff ℝ 2 J){K₀:NNReal}(hJK:LipschitzWith K₀ (gradient J)):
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
    let F₀:=momentum f (act η-ldir η)
    τ.map A=densityLaw (((volume:Measure X).prod volume).prod volume) g →
    ContDiff ℝ ω g → TameRatio g 1 → Relative g g →
    ∀(F:(X×X)×K→X)(_ : ContDiff ℝ ∞ F)(_ : Relative (fun z=>g z • F z) g)
      (P:Measure X)(ρ:Kernel X (X×K)) [IsMarkovKernel ρ](D:X→Frame (Fin d) (Fin d)),
      P=(τ.map ((order:((X×X)×K)→X×(X×K)) ∘ A)).fst →
      (τ.map ((order:((X×X)×K)→X×(X×K)) ∘ A))=P ⊗ₘ ρ →
      let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
      let W:=fun N:X=>∫z:X×K,g₀ (N,z) ∂((volume:Measure X).prod (volume:Measure K))
      let pN:=fun N z=>g₀ (N,z)/W N
      let T:=fun q=>(chart C (gain₀ q)).symm
      let mass:=fun N q (z:X×X)=>∫k:K,pairDensity (pN N) (T q (z,k))
      let L:=fun N q (z:X×X)=>log (mass N q z)+J z.1+‖z.2‖^2/2+
        log (HeatEquation.prefactor X (1-(gain₀ q)^2)/(HeatEquation.prefactor X 1)^2)
      let γ:=stdGaussian X
      let ν:=τ.prod γ
      let O:=fun p (z:Z m d×X)=>(side (d:=d) n z.1,VisitTerminalMarkedBayes.center (gain p) h
        (pair (d:=d) (act η) (ldir η) z.1)+sqrt (var (gain p) χ p h) • z.2)
      let high:=fun p=>(ρ.prod (Kernel.const X γ)).map (H p)
      (∀x,Regular (D x) a v (1/8) (1/2) ∧ (D x).μ=high v x ∧
        (D x).gain=VisitTerminalWindowTotalize.gain gain₀ a v ∧
        (D x).N=(fun _=>ContinuousLinearMap.id ℝ X) ∧
        (∀q,(D x).lo v q=L x (VisitTerminalWindowTotalize.clip a v q)) ∧
        (∀p∈Icc a v,(∀z,0<mass x p z) ∧ ContDiff ℝ 2 (L x p))) →
      (∀p∈Icc a v,ν.map (fun z=>((O p z).1.2,((O p z).1.1,(O p z).2)))=P ⊗ₘ high p) →
      (∀p∈Icc a v,ν[(fun z:Z m d×X=>F₀ z.1.1)|MeasurableSpace.comap (O p) inferInstance]=ᵐ[ν]
        (fun z=>(D (O p z).1.2).φ p ((O p z).1.1,(O p z).2))) →
      Measurable (fun q:(X×ℝ)×(X×X)=>(D q.1.1).pay v q.1.2 q.2) →
      Measurable (fun q:(X×ℝ)×(X×X)=>posScore ((D q.1.1).lo v q.1.2) q.2) →
      Measurable (fun q:(X×ℝ)×(X×X)=>(D q.1.1).φ q.1.2 q.2) →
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
      ∀p∈Icc a (a+1),Q p=if h<1/p then |∫N,(D N).E v p ∂P| else 0:=by
  intro X n hn K A g τ χ C gain₀ H F₀ hLaw hg ht hRel F hF hFR P ρ Rmark D eP hρ
    g₀ W pN T M L γ ν allObs high hFrame hRead hMark mPay mU mF S R κ refLaw u z w Q
  have mH(p:ℝ):Measurable (H p):=by
    change Measurable (fun z:(X×K)×X=>(z.1.1,gain₀ p • C z.1+sqrt (1-(gain₀ p)^2) • z.2))
    exact (measurable_fst.comp measurable_fst).prodMk
      (((C.continuous.measurable.comp measurable_fst).const_smul (gain₀ p)).add
        (measurable_snd.const_smul (sqrt (1-(gain₀ p)^2))))
  have hHi(N:X):high v N=(D N).μ:=(hFrame N).2.1.symm
  have hdGain(N:X):(D N).gain=VisitTerminalWindowTotalize.gain gain₀ a v:=(hFrame N).2.2.1
  have hNd(N:X):(D N).N=(fun _=>ContinuousLinearMap.id ℝ X):=(hFrame N).2.2.2.1
  have hReg(N:X):Regular (D N) a v (1/8) (1/2):=(hFrame N).1
  have hdL(N:X)(p:ℝ):(D N).lo v p=L N (clip a v p):=(hFrame N).2.2.2.2.1 p
  have hAnal(N:X)(p:ℝ)(hp:p∈Icc a v):(∀z,0<M N p z) ∧ ContDiff ℝ 2 (L N p):=
    (hFrame N).2.2.2.2.2 p hp
  have hRawHigh(q:ℝ)(N:X):high q N=((ρ N).prod γ).map (H q):=by
    change ((ρ.prod (Kernel.const X γ)).map (H q)) N=_
    rw [Kernel.map_apply _ (mH q),Kernel.prod_apply,Kernel.const_apply]
  let _:IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S τ))
  intro p hp
  by_cases hlive:h<1/p
  · have hp₀:10≤p:=ha.trans hp.1
    have hh':h∈Ioo 0 (1/p):=⟨hh,hlive⟩
    have hpv:p∈Icc a v:=⟨hp.1,by linarith only [hp.2,hv.1]⟩
    have hStep:p+2≤v+2:=by linarith only [hpv.2]
    have hCap:h*(p+2)≤3/2:=(mul_le_mul_of_nonneg_left hStep hh.le).trans hvp
    have eL(N:X):(D N).lo v p=L N p:=(hdL N p).trans (congrArg (L N) (clip_eq hpv))
    let O:=allObs p
    let O' := fun q:Z m d×X=>((O q).1.2,((O q).1.1,(O q).2))
    let F'₀:=fun q:Z m d×X=>F₀ q.1.1
    have mark:ν[F'₀|MeasurableSpace.comap O inferInstance]=ᵐ[ν]
        (fun q=>(D (O' q).1).φ p (O' q).2):=hMark p hpv
    obtain ⟨mp,mu',mf',mMark⟩:=VisitTerminalWindowMeasuredSlice.actual D (fun N=>L N p)
      v p eL mPay mU mF
    have cf(N:X):Differentiable ℝ ((D N).φ p):=((hReg N).prim p hp).fC.differentiable (by norm_num)
    let uncut:ℝ:=(∫q,∑j:Fin d,dens (κ q.1) R (gain p) χ p h q.2*
          VisitTerminalPairVariation.price (κ q.1) R (gain p) χ p h q.2 (u j) (z j) (w j) ∂refLaw)-
        (∫q,∑j:Fin d,dens (κ q.1) R (gain p) χ p h q.2*
          (post (κ q.1) R (gain p) χ p h q.2 (u j)*post (κ q.1) R (gain p) χ p h q.2 (w j)) ∂refLaw)
    have rawEq:uncut=∫N,(D N).E v p ∂P:=VisitTerminalActualWindowPointCanonical.actual μ hm f hμ hf hf₀ h4 η i hη hc hp₀ hh' hh₁ hCap
      ha hv hp J hJ hJK D P eP hLaw hg ht hRel F hF hFR ρ
      hρ hNd eL (fun N=>(hAnal N p hpv).1)
      (fun N=>(hAnal N p hpv).2) cf mMark mark hReg hdGain
      (fun N=>(hHi N).symm.trans (hRawHigh v N))
      mp (hRead p hpv) mu' mf'
    change (if h<1/p then |uncut| else 0)=_
    simp only [hlive,ite_true]
    exact congrArg abs rawEq
  · simp only [Q,ite_eq_right hlive]
end
end ColdStartV13.VisitTerminalWindowCutFromMarkedData
#print axioms ColdStartV13.VisitTerminalWindowCutFromMarkedData.actual
