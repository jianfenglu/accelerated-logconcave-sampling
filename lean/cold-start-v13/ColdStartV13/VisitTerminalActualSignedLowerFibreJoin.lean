import ColdStartV13.VisitTerminalActualLowerFrameVelocity
import ColdStartV13.VisitTerminalNativeLowerSignedFibre
import ColdStartV13.VisitTerminalOriginalLowerMassCurve
import ColdStartV13.VisitTerminalNativeSideDerivativeReorder
namespace ColdStartV13.VisitTerminalActualSignedLowerFibreJoin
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
set_option maxHeartbeats 1900000

/-- The original raw signed h derivative at the actual (Y,N) side is the
direct-plus-mixed signed payoff in the canonical original frame. Both
conditional versions and the actual side law are explicitly pinned. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    {h p:ℝ}(hh:0≤h)(hh₁:h≤1/10)(hp:10≤p)(hw:h*(p+2)≤3/2)
    (J:Space d→ℝ)(hJ:ContDiff ℝ 2 J)(upper:ℝ)(D:Space d→Frame (Fin d) (Fin d)):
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
    let r:=fun (N:X)(k:K)=>(W (N,k),E (N,k))
    let O:=fun z:Z m d×X=>(S z.1,VisitTerminalMarkedBayes.center b h (R z.1)+sqrt (var b χ p h) • z.2)
    let B:=fun z:Z m d×X=>momentum f (e-l) z.1.1
    let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
    let A₁:=((order:((X×X)×K)→X×(X×K)) ∘ A)
    let P:=(τ.map A₁).fst
    let mN:=fun N:X=>∫z:X×K,g₀ (N,z) ∂((volume:Measure X).prod (volume:Measure K))
    let gN:=fun N z=>g₀ (N,z)/mN N
    let prior:=fun N y=>densityLaw (volume:Measure K) (fun k=>gN N (y,k)/(∫u:K,gN N (y,u)))
    let s:=scaledGain χ h p
    let C:=fixedRead (d:=d) n e l hn χ h
    let T:=(chart C s).symm
    let den:=fun N (z:X×X)=>∫k:K,pairDensity (gN N) (T (z,k))
    let z₀:=log (HeatEquation.prefactor X (1-s^2)/(HeatEquation.prefactor X 1)^2)
    let L:=fun N (z:X×X)=>log (den N z)+J z.1+‖z.2‖^2/2+z₀
    let φ:=fun z:(X×X)×X=>(D z.1.2).φ p (z.1.1,z.2)
    let U:=fun q (z:Z m d)=>pos f q (fun y=>fderiv ℝ J y q) z.1
    τ.map A=densityLaw (((volume:Measure X).prod volume).prod volume) g →
    ContDiff ℝ ω g → TameRatio g 1 → Relative g g →
    ∀(F:((X×X)×K)→X)(_ : ContDiff ℝ ∞ F)(_ : Relative (fun z=>g z • F z) g)
      (ρ:Kernel X (X×K)) [IsMarkovKernel ρ],τ.map A₁=P ⊗ₘ ρ →
    (∀N,(D N).N=(fun _=>ContinuousLinearMap.id ℝ X)) →
    (∀N,(D N).lo upper p=L N) →
    (∀N z,0<den N z) → (∀N,ContDiff ℝ 2 (L N)) →
    (∀N,Differentiable ℝ ((D N).φ p)) → Measurable φ →
    ν[B|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (φ ∘ O) →
    let Ky:=ρ.map (Prod.fst:X×K→X)
    ∀ᵐ N∂P,∀ᵐ y∂Ky N,
      b⁻¹*(∑j:Fin d,∫o:X,deriv (fun t:ℝ=>mass (κ (y,N)) R (U (std j)) b χ p t o*
        (⟪std j,o⟫_ℝ+normal (κ (y,N)) R b χ p t (std j) o)) h)=
      ∫o,⟪posScore ((D N).lo upper p) (y,o),(D N).φ p (y,o)⟫_ℝ+
        (D N).pay upper p (y,o) ∂observation (prior N y) (r N) b χ p h:=by
  intro X n hn K A g γ τ ν χ b e l R S κ W E r O B g₀ A₁ P mN gN prior s C T den z₀ L φ U
    hLaw hg ht hRel F hF hFR ρ hMark hρ hId hL hDen cL cφ mφ eφ Ky
  have gPos(z:(X×X)×K):0<g z:=mul_pos (mul_pos (hf₀ _) (stdDensity_pos _)) hc
  obtain ⟨_,hω,ht₀,hR₀,_,_⟩:=VisitTerminalOriginalSideOrder.actual (τ.map A) g hLaw hg ht gPos hRel g
    (hg.of_le (by simp)) hRel
  have normN(N:X):0<mN N ∧ TameRatio (gN N) 1:=by
    have H:=VisitTerminalPhysicalSideSlice.actual g₀ hω ht₀ g₀ (hω.of_le (by simp)) hR₀ N
    exact ⟨H.1,H.2.2.1⟩
  have rwVel:=VisitTerminalActualLowerFrameVelocity.actual μ hm f hμ hf hf₀ h4 η i hη hc hh hh₁ hp hw
    hLaw hg ht hRel F hF hFR φ mφ (fun N=>(cφ N).continuous) eφ
  have mC(j:Fin d):=VisitTerminalOriginalLowerMassCurve.actual μ f hf hf₀ η i hη hc hp J hJ hLaw hg ht hRel (std j)
  have aMass:=ae_all_iff.2 mC
  have mA₁:Measurable A₁:=order.continuous.measurable.comp A.continuous.measurable
  let _:IsProbabilityMeasure (τ.map A₁):=(Measure.isProbabilityMeasure_map_iff mA₁.aemeasurable).2 inferInstance
  let _:IsProbabilityMeasure P:=inferInstanceAs (IsProbabilityMeasure (τ.map A₁).fst)
  have hS:τ.map S=(P ⊗ₘ Ky).map Prod.swap:=by
    rw [show P ⊗ₘ Ky=(P ⊗ₘ ρ).map (Prod.map id (Prod.fst:X×K→X)) from
      Measure.compProd_map measurable_fst,Measure.map_map measurable_swap
        (measurable_id.prodMap measurable_fst),←hρ,
      Measure.map_map (measurable_swap.comp (measurable_id.prodMap measurable_fst)) mA₁]
    rfl
  rw [hS] at aMass
  have hMass:=Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_swap.aemeasurable aMass)
  have hb:b≠0:=(VisitTerminalJointFactor.gain_pos (by linarith)).ne'
  obtain ⟨hv,hs,hrow⟩:=VisitTerminalFixedNReadDirection.actual (d:=d) η i hη hh hh₁ hp hw
  filter_upwards [rwVel,hMass] with N hvN hcN
  filter_upwards [hcN] with y hy
  have eM(j:Fin d)(o:X):
      (fun t:ℝ=>mass (κ (y,N)) R (U (std j)) b χ p t o*
        (⟪std j,o⟫_ℝ+normal (κ (y,N)) R b χ p t (std j) o))=
      (fun t:ℝ=>mass (prior N y) (r N)
        (fun k=>fderiv ℝ (log ∘ gN N) (y,k) (std j,0)+fderiv ℝ J y (std j)) b χ p t o*
        (⟪std j,o⟫_ℝ+normal (prior N y) (r N) b χ p t (std j) o)):=
    hy j o
  simp_rw [eM]
  exact VisitTerminalNativeLowerSignedFibre.actual g ht gPos W E N y J
    (hJ.differentiable (by norm_num)) C (normN N).1 hb hv hs (fun y' k=>(hrow y' N k).2)
    z₀ (D N) upper (hId N) (normN N).2 (hDen N) (hL N) (cL N) (cφ N) hvN
end
end ColdStartV13.VisitTerminalActualSignedLowerFibreJoin
#print axioms ColdStartV13.VisitTerminalActualSignedLowerFibreJoin.actual
