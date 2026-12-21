import ColdStartV13.VisitTerminalNativeVelocityPointwise
import ColdStartV13.VisitTerminalActualRawVelocityFrame
import ColdStartV13.VisitTerminalOriginalObservedScoreTests
namespace ColdStartV13.VisitTerminalActualLowerFrameVelocity
open Set Filter Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalFixedNPhysicalRead ColdStartV13.VisitTerminalActualCompactGain
open ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalPaidPhysical (curr)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.VisitTerminalOriginalSideOrder (order)
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_pos)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory RealInnerProductSpace Gradient
noncomputable section
set_option maxHeartbeats 1600000

/-- The exact lower momentum velocity on the original fixed-N frame, on
one conull original N-set and every spatial/observed coordinate there.
The original signed-mark CE is consumed on its very own raw tape. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    {h p:ℝ}(hh:0≤h)(hh₁:h≤1/10)(hp:10≤p)(hw:h*(p+2)≤3/2):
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
    let W:=VisitTerminalFixedNReadDirection.read (d:=d) n e hn
    let D:=VisitTerminalFixedNReadDirection.read (d:=d) n (e-l) hn
    let O:=fun z:Z m d×X=>(side (d:=d) n z.1,VisitTerminalMarkedBayes.center b h (pair (d:=d) e l z.1)+
      sqrt (var b χ p h) • z.2)
    let B:=fun z:Z m d×X=>momentum f (e-l) z.1.1
    let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
    let P:=(τ.map ((order:((X×X)×K)→X×(X×K)) ∘ A)).fst
    let mass:=fun N:X=>∫z:X×K,g₀ (N,z) ∂((volume:Measure X).prod (volume:Measure K))
    let gN:=fun N z=>g₀ (N,z)/mass N
    let prior:=fun N y=>densityLaw (volume:Measure K) (fun k=>gN N (y,k)/(∫u:K,gN N (y,u)))
    τ.map A=densityLaw (((volume:Measure X).prod volume).prod volume) g →
    ContDiff ℝ ω g → TameRatio g 1 → Relative g g →
    ∀(F:((X×X)×K)→X)(_ : ContDiff ℝ ∞ F)(_ : Relative (fun z=>g z • F z) g)
      (φ:(X×X)×X→X),Measurable φ → (∀N,Continuous (fun z:X×X=>φ ((z.1,N),z.2))) →
      ν[B|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (φ ∘ O) →
    ∀ᵐ N∂P,∀j:Fin d,∀z:X×X,
      curr (b:=b) (χ:=χ) (p:=p) (h:=h) (prior N z.1) (fun k:K=>(W (N,k),D (N,k)))
        (fun _=>1) (std j) z.2=b*⟪φ ((z.1,N),z.2),std j⟫_ℝ:=by
  intro X n hn K A g γ τ ν χ b e l W D O B g₀ P mass gN prior hLaw hg ht hRel F hF hFR φ mφ cφ eφ
  let A₀:=A.toHomeomorph.toMeasurableEquiv
  let r:=pair (d:=d) e l
  let C:=fixedRead (d:=d) n e l hn χ h
  let s:=scaledGain χ h p
  let F₀:=F ∘ (order.symm:X×(X×K)→(X×X)×K)
  have eG(z:(X×X)×K):0<g z:=mul_pos (mul_pos (hf₀ _) (stdDensity_pos _)) hc
  have hGω:ContDiff ℝ ∞ g:=hg.of_le (by simp)
  have hFR₀:ContDiff ℝ ∞ (fun z=>g z • F z):=hGω.smul hF
  obtain ⟨hOrd,hω,hT,hR,hFrel,_⟩:=VisitTerminalOriginalSideOrder.actual (τ.map A) g hLaw hg ht eG hRel
    (fun z=>g z • F z) hFR₀ hFR
  let A₁:=((order:((X×X)×K)→X×(X×K)) ∘ A)
  let ν₁:=τ.map A₁
  have mA₁:Measurable A₁:=order.continuous.measurable.comp A.continuous.measurable
  let _:IsProbabilityMeasure ν₁:=(Measure.isProbabilityMeasure_map_iff mA₁.aemeasurable).2 inferInstance
  have hν₁:ν₁=densityLaw ((volume:Measure X).prod ((volume:Measure X).prod (volume:Measure K))) g₀:=by
    dsimp only [ν₁,A₁]
    rw [←Measure.map_map order.continuous.measurable A.continuous.measurable]
    exact hOrd
  have hF₀:ContDiff ℝ ∞ F₀:=hF.comp (order:((X×X)×K)≃L[ℝ]X×(X×K)).symm.contDiff
  obtain ⟨_,_,hP,_,hPN,_⟩:=VisitTerminalPhysicalSideDisintegration.actual ν₁ g₀ hω hT hR F₀ hF₀ hFrel hν₁
  have aP:P≪volume:=by
    change ν₁.fst≪volume
    rw [hP]
    exact withDensity_absolutelyContinuous _ _
  have mPos(N:X):0<mass N:=(VisitTerminalPhysicalSideSlice.actual g₀ hω hT g₀ (hω.of_le (by simp)) hR N).1
  have tN(N:X):TameRatio (gN N) 1:=(hPN N).2.1
  obtain ⟨hv,hs,hrow⟩:=VisitTerminalFixedNReadDirection.actual (d:=d) η i hη hh hh₁ hp hw
  have eRaw:=VisitTerminalActualRawVelocityFrame.actual μ hm f hμ hf hf₀ h4 η i hη hh hh₁ hp hw φ mφ eφ
  apply ae_all_iff.2
  intro j
  exact VisitTerminalNativeVelocityPointwise.actual τ A₀ g ht eG hLaw r r.continuous.measurable W D
    (fun y N k=>(hrow y N k).1) C (s:=s) hv hs (fun y N k=>(hrow y N k).2)
    P aP mass mPos tN φ cφ (std j) (eRaw (std j))
end
end ColdStartV13.VisitTerminalActualLowerFrameVelocity
#print axioms ColdStartV13.VisitTerminalActualLowerFrameVelocity.actual
