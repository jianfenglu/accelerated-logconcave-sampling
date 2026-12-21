import ColdStartV13.VisitTerminalActualMixedUpperMoments
import ColdStartV13.VisitTerminalNativeSameLowerRead
namespace ColdStartV13.VisitTerminalOriginalDirectFibreMoment
open Set Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalFixedNPhysicalRead ColdStartV13.VisitTerminalActualCompactGain
open ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (position momentum)
open ColdStartV13.VisitTerminalOriginalSideOrder (order)
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitPositionMixedScore (posScore)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory RealInnerProductSpace Gradient
noncomputable section
set_option maxHeartbeats 1700000

/-- The direct signed term of the original one-row identity is L¹ after
the unconditioned N average, because it is the true product of two
conditional L² fields on the same physical O_h. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    {h p v:ℝ}(hh:0≤h)(hh₁:h≤1/10)(hp:10≤p)(hw:h*(p+2)≤3/2)
    (J:Space d→ℝ)(hJ:ContDiff ℝ 2 J){lJ:NNReal}(hJK:LipschitzWith lJ (gradient J))
    (P:Measure (Space d))[IsProbabilityMeasure P]
    (K₀:Kernel (Space d) (Space d×Space d))[IsMarkovKernel K₀]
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
    let O:=fun z:Z m d×X=>(S z.1,VisitTerminalMarkedBayes.center b h (R z.1)+sqrt (var b χ p h) • z.2)
    let Q:=fun z:Z m d×X=>((O z).1.2,((O z).1.1,(O z).2))
    let U:=fun z:Z m d×X=>position f J z.1.1
    let B:=fun z:Z m d×X=>momentum f (e-l) z.1.1
    let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
    let mN:=fun N:X=>∫z:X×K,g₀ (N,z) ∂((volume:Measure X).prod (volume:Measure K))
    let gN:=fun N z=>g₀ (N,z)/mN N
    let s:=scaledGain χ h p
    let C:=fixedRead (d:=d) n e l hn χ h
    let T:=(chart C s).symm
    let den:=fun N (z:X×X)=>∫k:K,pairDensity (gN N) (T (z,k))
    let L:=fun N (z:X×X)=>log (den N z)+J z.1+‖z.2‖^2/2+
      log (HeatEquation.prefactor X (1-s^2)/(HeatEquation.prefactor X 1)^2)
    let φ:=fun z:X×(X×X)=>(D z.1).φ p z.2
    let u:=fun z:X×(X×X)=>posScore (L z.1) z.2
    let direct:=fun N=>∫z,⟪posScore ((D N).lo v p) z,(D N).φ p z⟫_ℝ ∂retainedLower (D N).μ (time (D N).gain v p)
    τ.map A=densityLaw (((volume:Measure X).prod volume).prod volume) g →
    ContDiff ℝ ω g → TameRatio g 1 → Relative g g →
    (∀N,(D N).lo v p=L N) →
    (∀N z,0<den N z) → (∀N,Differentiable ℝ (L N)) →
    Measurable u → Measurable φ →
    ν.map Q=P ⊗ₘ K₀ →
    (∀N,K₀ N=retainedLower (D N).μ (time (D N).gain v p)) →
    ν[B|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (φ ∘ Q) →
    Integrable direct P ∧
      (∫N,direct N ∂P)=∫z,⟪ν[U|MeasurableSpace.comap O inferInstance] z,ν[B|MeasurableSpace.comap O inferInstance] z⟫_ℝ ∂ν:=by
  intro X n hn K A g γ τ ν χ b e l R S O Q U B g₀ mN gN s C T den L φ u direct
    hLaw hg ht hR hLo hDen dL mu mf hMap hK eφ
  have scalar:=VisitTerminalOriginalScorePosteriorRead.actual μ f hf hf₀ η i hη hc J hJ
    hh hh₁ hp hw hLaw hg ht hR hDen dL
  obtain ⟨eu,_,_⟩:=VisitTerminalScoreTestsToVectorCE.actual μ hm f hf hf₀ h4 hμ η i hη J hJ hJK
    hh hh₁ hp hw L (fun q=>scalar.mono (fun yn hz o=>hz q o))
  have mo:Measurable O:=by
    change Measurable (fun z:Z m d×X=>(S z.1,
      VisitTerminalMarkedBayes.center b h (R z.1)+sqrt (var b χ p h) • z.2))
    apply (S.continuous.measurable.comp measurable_fst).prodMk
    have mR:Measurable (fun z:Z m d×X=>R z.1):=R.continuous.measurable.comp measurable_fst
    unfold VisitTerminalMarkedBayes.center
    have ms:Measurable (fun z:Z m d×X=>sqrt (var b χ p h) • z.2):=
      (measurable_snd : Measurable (Prod.snd:Z m d×X→X)).const_smul (sqrt (var b χ p h))
    exact (((measurable_fst.comp mR).add ((measurable_snd.comp mR).const_smul h)).const_smul b).add ms
  have mq:Measurable Q:=((measurable_snd.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).comp mo
  obtain ⟨hmom,_,_,_,u4⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 J hJK
  have iU:MemLp U 2 ν:=(((u4.mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).comp_fst γ).comp_fst γ)
  have iB:MemLp B 2 ν:=(((((hmom (e-l)).2).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).comp_fst γ).comp_fst γ)
  have u2:MemLp (ν[U|MeasurableSpace.comap O inferInstance]) 2 ν:=OUProjection.memLp_condExp mo.comap_le iU
  have b2:MemLp (ν[B|MeasurableSpace.comap O inferInstance]) 2 ν:=OUProjection.memLp_condExp mo.comap_le iB
  let G:=fun z:X×(X×X)=>⟪u z,φ z⟫_ℝ
  have mG:Measurable G:=(show Continuous (fun z:X×X=>⟪z.1,z.2⟫_ℝ) from
    continuous_fst.inner continuous_snd).measurable.comp (mu.prodMk mf)
  have aeq:(G ∘ Q)=ᵐ[ν] (fun z=>⟪ν[U|MeasurableSpace.comap O inferInstance] z,ν[B|MeasurableSpace.comap O inferInstance] z⟫_ℝ):=by
    filter_upwards [eu,eφ] with z zu zf
    change ⟪u (Q z),φ (Q z)⟫_ℝ=_
    change ν[B|MeasurableSpace.comap O inferInstance] z=φ (Q z) at zf
    rw [←zf]
    exact congrArg (fun U=>⟪U,ν[B|MeasurableSpace.comap O inferInstance] z⟫_ℝ) zu
  have iG₀:Integrable (G ∘ Q) ν:=(VisitAdjointHilbertPair.inner_pair_energy ν _ _ u2 b2).1.congr aeq.symm
  have iG:Integrable G (P ⊗ₘ K₀):=by
    rw [←hMap]
    exact (integrable_map_measure mG.aestronglyMeasurable mq.aemeasurable).2 iG₀
  have eq (N:X):(∫z,G (N,z) ∂K₀ N)=direct N:=by rw [hK];simp only [G,u,φ,direct,hLo]
  refine ⟨iG.integral_compProd.congr (ae_of_all _ eq),?_⟩
  calc
    _=∫N,(∫z,G (N,z) ∂K₀ N) ∂P:=integral_congr_ae (ae_of_all _ (fun N=>(eq N).symm))
    _=∫z,G z ∂P ⊗ₘ K₀:=(Measure.integral_compProd iG).symm
    _=∫z,G (Q z) ∂ν:=by rw [←hMap];exact integral_map mq.aemeasurable mG.aestronglyMeasurable
    _=_:=integral_congr_ae aeq
end
end ColdStartV13.VisitTerminalOriginalDirectFibreMoment
#print axioms ColdStartV13.VisitTerminalOriginalDirectFibreMoment.actual
