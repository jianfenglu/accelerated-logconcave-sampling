import ColdStartV13.VisitTerminalActualNativeWindowPoint
namespace ColdStartV13.VisitTerminalActualWindowPointCanonical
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
set_option maxHeartbeats 900000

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
    (D:Space d→Frame (Fin d) (Fin d))(P:Measure (Space d)):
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
    let P₀:=(τ.map A₁).fst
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
    P=P₀ → τ.map A=densityLaw (((volume:Measure X).prod volume).prod volume) g →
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
    let z:=fun (j:Fin d)(q:Z m d)=>VisitTerminalOriginalMarks.raw f l (std j) q.1
    let w:=fun (j:Fin d)(q:Z m d)=>VisitTerminalOriginalMarks.raw f (e-l) (std j) q.1
    let d₀:=fun q:(X×X)×X=>VisitTerminalPairedRow.dens (κ q.1) R b χ p h q.2
    let post₀:=fun (F:Z m d→ℝ)(q:(X×X)×X)=>VisitTerminalRowLikelihood.post (κ q.1) R b χ p h q.2 F
    (∫q,∑j:Fin d,d₀ q*VisitTerminalPairVariation.price (κ q.1) R b χ p h q.2
        (U (std j)) (z j) (w j) ∂V₀)-
      (∫q,∑j:Fin d,d₀ q*(post₀ (U (std j)) q*post₀ (w j) q) ∂V₀)=
      ∫N,(D N).E v p ∂P:=by
  intro X n hn K A g γ τ ν χ b e l R S κ W E r O B g₀ A₁ P₀ mN gN prior s C T den z₀ L φ U
    eP hLaw hg ht hRel F hF hFR ρ hMark hρ hId hL hDen cL cφ mφ eφ hReg hGain hHigh hPay obs high
    hObs mU mφ' V₀ z w d₀ post₀
  have hρ₀:τ.map A₁=P₀ ⊗ₘ ρ:=hρ.trans (congrArg (fun M:Measure X=>M ⊗ₘ ρ) eP)
  let K₀:Kernel X (X×X):=(ρ.prod (Kernel.const X γ)).map (high p)
  have hObs₀:ν.map obs=P₀ ⊗ₘ K₀:=hObs.trans (congrArg (fun M:Measure X=>M ⊗ₘ K₀) eP)
  have eq:=VisitTerminalActualNativeWindowPoint.actual μ hm f hμ hf hf₀ h4 η i hη hc hp₀ hh hh₁ hw
    ha hv hp J hJ hJK D hLaw hg ht hRel F hF hFR ρ hρ₀ hId hL hDen cL cφ mφ eφ hReg hGain hHigh hPay
    hObs₀ mU mφ'
  exact eq.trans (congrArg (fun M:Measure X=>∫N,(D N).E v p ∂M) eP.symm)
end
end ColdStartV13.VisitTerminalActualWindowPointCanonical
#print axioms ColdStartV13.VisitTerminalActualWindowPointCanonical.actual
