import ColdStartV13.VisitTerminalOriginalSignedVector
import ColdStartV13.VisitTerminalOriginalFibreReads
import ColdStartV13.VisitTerminalRawNFrameRead
import ColdStartV13.VisitTerminalPhysicalSideSlice
namespace ColdStartV13.VisitTerminalOriginalFFrameRead
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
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
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped RealInnerProductSpace ContDiff ProbabilityTheory MeasureTheory Gradient
noncomputable section
set_option maxHeartbeats 1500000

/-- The native mark in the actual fixed-N frame is the conditional projection
of the literal original transverse E row, on the same whole raw (Y,N,O_h)
observation. Its signed numerator and density ratios are unchanged. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)(h4:fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c):
    let X:=Space d
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let K:=Space (rank d n)
    let A:=(bc m d).trans (physical n hn)
    let g:=fun z=>pairDensity f (A.symm z)*c
    let γ:=stdGaussian X
    let τ:=μ.prod γ
    let M:=((volume:Measure X).prod volume).prod (volume:Measure K)
    let χ:=(rho η)⁻¹^2
    let e:=act η
    let l:=ldir η
    let W:=fun n₀:X=>∫u:X×K,g ((u.1,n₀),u.2) ∂((volume:Measure X).prod (volume:Measure K))
    let pN:=fun n₀ z=>g ((z.1,n₀),z.2)/W n₀
    τ.map A=densityLaw M g →
      ContDiff ℝ ω g → TameRatio g 1 →
      ∀a:ℕ→ℕ, (∀k,∃D≥0,∀z,‖iteratedFDeriv ℝ k g z‖≤D*(1+‖z‖)^(a k)*g z) →
      ∃F:((X×X)×K)→X,ContDiff ℝ ∞ F ∧ Relative (fun z=>g z • F z) g ∧
      (∀z:Z m d,F (A z)=momentum f (e-l) z.1) ∧
      ∀{h p:ℝ},0≤h→h≤1/10→10≤p→h*(p+2)≤3/2→
        let C:=fixedRead n e l hn χ h
        let s:=scaledGain χ h p
        let T:=(chart C s).symm
        let O:=fun z:Z m d×X=>(side n z.1,VisitTerminalMarkedBayes.center (gain p) h (pair e l z.1)+
          sqrt (var (gain p) χ p h) • z.2)
        let phi:=fun n₀ (z:X×X)=>(∫k:K,pairDensity (pN n₀) (T (z,k)))⁻¹ •
          (∫k:K,pairDensity (pN n₀) (T (z,k)) • F (((T (z,k)).1.1,n₀),(T (z,k)).1.2))
        (τ.prod γ)[(fun z:Z m d×X=>momentum f (e-l) z.1.1)|MeasurableSpace.comap O inferInstance]=ᵐ[τ.prod γ]
          (fun z=>phi (O z).1.2 ((O z).1.1,(O z).2)):=by
  intro X n hn K A g γ τ M χ e l W pN hLaw hg hT a hA
  have gPos(z:(X×X)×K):0<g z:=mul_pos (mul_pos (hf₀ _) (VisitComplementDensity.stdDensity_pos _)) hc
  have hRel:Relative g g:=by
    intro k
    obtain ⟨D,hD,hr⟩:=hA k
    exact ⟨D,hD,a k,hr⟩
  obtain ⟨hF,hFR,_,eF⟩:=VisitTerminalOriginalVectorMark.actual f hf hf₀ n hn (e-l) hc
    (hg.of_le (by simp)) hRel
  let F:=fun x:(X×X)×K=> (InnerProductSpace.toDual ℝ X).symm
      ((fderiv ℝ (log ∘ g) x).comp
        ((physical n hn).toContinuousLinearMap.comp ((0:X→L[ℝ]X).prod (fill (e-l)))))+
      (((row (d:=d) (e-l)).comp (ContinuousLinearMap.snd ℝ X (C m→L[ℝ]X))).comp (physical n hn).symm.toContinuousLinearMap) x
  have h4F:MemLp (momentum f (e-l)) 4 μ:=((VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4
    (fun _=>0) (K:=0) (by simp [gradient_fun_const,LipschitzWith])).1 (e-l)).2
  have iF:Integrable F (τ.map A):=(integrable_map_measure hF.continuous.aestronglyMeasurable A.continuous.measurable.aemeasurable).2
    (((h4F.integrable (by norm_num)).comp_fst γ).congr (ae_of_all _ (fun z=>(eF z).symm)))
  let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
  obtain ⟨_,hω,ht,rp,_,_⟩:=VisitTerminalOriginalSideOrder.actual (τ.map A) g hLaw hg hT gPos hRel g (hg.of_le (by simp)) hRel
  have mm:Measurable W:=hω.continuous.stronglyMeasurable.integral_prod_right'.measurable
  have mmPos(x:X):0<W x:=(VisitTerminalPhysicalSideSlice.actual g₀ hω ht g₀ (hω.of_le (by simp)) rp x).1
  refine ⟨F,hF,hFR,eF,?_⟩
  intro h p hh hh₁ hp hw C' s T O phi
  let A₀:((X×X)×K)→L[ℝ](X×K):=
    ((ContinuousLinearMap.fst ℝ X X).comp (ContinuousLinearMap.fst ℝ (X×X) K)).prod
      (ContinuousLinearMap.snd ℝ (X×X) K)
  let R:((X×X)×K)→L[ℝ]X:=(s • C').comp A₀
  have hR(y n₀:X)(k:K):R ((y,n₀),k)=(s • C') (y,k):=rfl
  have hO(z:Z m d×X):O z=((A z.1).1,R (A z.1)+safeStd s • z.2):=
    VisitTerminalOriginalObsPointwise.actual η i hη hh hh₁ hp hw z.1 z.2
  have H:=VisitTerminalRawNFrameRead.actual τ A A.continuous.measurable g hLaw hg gPos hT a hA F hF iF
    R (s • C') hR (safePos s) W mm mmPos O hO
  change (τ.prod γ)[(fun z:Z m d×X=>F (A z.1))|MeasurableSpace.comap O inferInstance]=ᵐ[τ.prod γ] _ at H
  have e:(fun z:Z m d×X=>F (A z.1))=(fun z=>momentum f (e-l) z.1.1):=funext fun z=>eF z.1
  rw [e] at H
  exact H
end
end ColdStartV13.VisitTerminalOriginalFFrameRead
#print axioms ColdStartV13.VisitTerminalOriginalFFrameRead.actual
