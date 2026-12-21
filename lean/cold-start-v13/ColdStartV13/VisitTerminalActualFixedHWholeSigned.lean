import Mathlib.Probability.Kernel.Disintegration.Unique
import ColdStartV13.VisitTerminalActualSignedLowerFibreJoin
import ColdStartV13.VisitTerminalOriginalFixedHCarrier
import ColdStartV13.VisitTerminalIdentityLowerPayIntegrable
import ColdStartV13.VisitTerminalNativeLowerObservationFubini
import ColdStartV13.VisitTerminalNativeNDisintegrate
import ColdStartV13.VisitTerminalNativeOuterSignedFubini
namespace ColdStartV13.VisitTerminalActualFixedHWholeSigned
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
set_option maxHeartbeats 2600000

open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitTerminalWindowTotalize (clip)

/-- Exact original h derivative throughout a lower window: direct plus the
signed #89 output, with the same unconditioned N measure and true fixed-
N lower Haar observation. No unsigned joint mixed integral appears. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    {h a v p:ℝ}(hp₀:10≤p)(hh:h∈Ioo 0 (1/p))(hh₁:h≤1/10)(hw:h*(p+2)≤3/2)
    (_ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hp:p∈Icc a (a+1))
    (J:Space d→ℝ)(hJ:ContDiff ℝ 2 J){lJ:NNReal}(hJK:LipschitzWith lJ (gradient J))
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
    let κ:=condDistrib id S τ
    let W:=VisitTerminalFixedNReadDirection.read (d:=d) n e hn
    let E:=VisitTerminalFixedNReadDirection.read (d:=d) n (e-l) hn
    let _r:=fun (N:X)(k:K)=>(W (N,k),E (N,k))
    let O:=fun z:Z m d×X=>(S z.1,VisitTerminalMarkedBayes.center b h (R z.1)+sqrt (var b χ p h) • z.2)
    let B:=fun z:Z m d×X=>momentum f (e-l) z.1.1
    let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
    let A₁:=((order:((X×X)×K)→X×(X×K)) ∘ A)
    let P:=(τ.map A₁).fst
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
    τ.map A=densityLaw (((volume:Measure X).prod volume).prod volume) g →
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
    let Q:=fun N (z:X×X)=>⟪posScore ((D N).lo v p) z,(D N).φ p z⟫_ℝ
    let direct:=fun N=>∫z,Q N z ∂retainedLower (D N).μ (time (D N).gain v p)
    let V₀:=(τ.map S).prod (volume:Measure X)
    let raw:=fun j (z:(X×X)×X)=>b⁻¹*deriv (fun t:ℝ=>mass (κ z.1) R (U (std j)) b χ p t z.2*
      (⟪std j,z.2⟫_ℝ+normal (κ z.1) R b χ p t (std j) z.2)) h
    Integrable direct P →
    Integrable (fun N=>(D N).E v p) P ∧
    (∫z,∑j:Fin d,raw j z ∂V₀)=(∫N,direct N ∂P)+∫N,(D N).E v p ∂P:=by
  intro X n hn K A g γ τ ν χ b e l R S κ W E r O B g₀ A₁ P mN gN prior s C T den z₀ L φ U
    hLaw hg ht hRel F hF hFR ρ hMark hρ hId hL hDen cL cφ mφ eφ hReg hGain hHigh hPay q direct V₀ raw iDirect
  let Ky:=ρ.map (Prod.fst:X×K→X)
  let Z:=Ky.prod (Kernel.const X (volume:Measure X))
  let A':X×(X×X)→(X×X)×X:=fun z=>((z.2.1,z.1),z.2.2)
  let m:Measure X:=volume
  have mA₁:Measurable A₁:=order.continuous.measurable.comp A.continuous.measurable
  let _:IsProbabilityMeasure (τ.map A₁):=(Measure.isProbabilityMeasure_map_iff mA₁.aemeasurable).2 inferInstance
  let _:IsProbabilityMeasure P:=inferInstanceAs (IsProbabilityMeasure (τ.map A₁).fst)
  have hFibre:=VisitTerminalActualSignedLowerFibreJoin.actual μ hm f hμ hf hf₀ h4 η i hη hc
    hh.1.le hh₁ hp₀ hw J hJ v D hLaw hg ht hRel F hF hFR ρ hρ hId hL hDen cL cφ mφ eφ
  have iRaw(j:Fin d):Integrable (raw j) V₀:=
    (VisitTerminalOriginalFixedHCarrier.actual μ hm f hμ hf hf₀ h4 η i hη J hJK hp₀ hh (std j)).2.1
  have hMP:MeasurePreserving A' (P ⊗ₘ Z) V₀:=
    VisitTerminalNativeSideDerivativeReorder.actual τ A₁ mA₁ P ρ hρ (volume:Measure X)
  have iC(j:Fin d):Integrable (raw j ∘ A') (P ⊗ₘ Z):=
    (hMP.integrable_comp (iRaw j).aestronglyMeasurable).2 (iRaw j)
  have iN:∀ᵐ N∂P,∀j:Fin d,Integrable (fun z:X×X=>raw j ((z.1,N),z.2)) ((Ky N).prod m):=by
    apply ae_all_iff.2
    intro j
    filter_upwards [(Measure.integrable_compProd_iff (iC j).aestronglyMeasurable).1 (iC j) |>.1] with N H
    exact (show Z N=(Ky N).prod m by rw [Kernel.prod_apply,Kernel.const_apply]) ▸ H
  have eP:p∈Icc a v:=⟨hp.1,by linarith [hp.2,hv.1]⟩
  have eV:v∈Icc a v:=⟨by linarith [hv.1],le_rfl⟩
  have gPos(z:(X×X)×K):0<g z:=mul_pos (mul_pos (hf₀ _) (stdDensity_pos _)) hc
  obtain ⟨hA,gg,gt,gR,gF,_⟩:=VisitTerminalOriginalSideOrder.actual (τ.map A) g hLaw hg ht gPos hRel
    (fun z=>g z • F z) ((hg.of_le (by simp)).smul hF) hFR
  let F₀:=F ∘ (order.symm:X×(X×K)→(X×X)×K)
  have hF₀:ContDiff ℝ ∞ F₀:=hF.comp (order:((X×X)×K)≃L[ℝ]X×(X×K)).symm.contDiff
  have hA':τ.map A₁=densityLaw ((volume:Measure X).prod ((volume:Measure X).prod (volume:Measure K))) g₀:=by
    rw [show A₁=(order:((X×X)×K)→X×(X×K)) ∘ A from rfl,
      ←Measure.map_map order.continuous.measurable A.continuous.measurable]
    exact hA
  obtain ⟨kMark,law,_,df,rf,_⟩:=VisitTerminalPhysicalSideDisintegration.actual (τ.map A₁) g₀ gg gt gR F₀ hF₀ gF hA'
  let ρ₀:=VisitPositiveNormalizedFibre.fibre ((volume:Measure X).prod (volume:Measure K)) (ENNReal.ofReal ∘ g₀)
  let _:IsMarkovKernel ρ₀:=kMark
  have eρ₁:ρ=ᵐ[P] (τ.map A₁).condKernel:=eq_condKernel_of_measure_eq_compProd ρ hρ
  have eρ₀:ρ₀=ᵐ[P] (τ.map A₁).condKernel:=eq_condKernel_of_measure_eq_compProd ρ₀ law
  have eρ:ρ=ᵐ[P] ρ₀:=eρ₁.trans eρ₀.symm
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  obtain ⟨_,hVar,hRow⟩:=VisitTerminalFixedNReadDirection.actual (d:=d) η i hη hh.1.le hh₁ hp₀ hw
  have sSmall:s^2<1:=by
    have H:=(scaled_gain_bounds hχ hχ' hh.1.le hh₁ hp₀ hw).2.2.1
    change _≤1-s^2 at H
    have pc:0<3/(4*(1+p)):=by positivity
    linarith
  have hσ:sqrt (1-s^2)=sqrt (var b χ p h):=by
    have hS:safeStd s=sqrt (1-s^2):=by simp [safeStd,sSmall]
    rw [←hVar,sqrt_sq (safePos s).le,hS]
  have iR:Integrable (fun z=>∑j:Fin d,raw j z) V₀:=
    integrable_finsetSum Finset.univ (fun j _=>iRaw j)
  refine VisitTerminalNativeOuterSignedFubini.actual τ A₁ mA₁ P ρ hρ m
    (fun z=>∑j:Fin d,raw j z) direct (fun N=>(D N).E v p) iDirect iR ?_
  filter_upwards [iN,hFibre,eρ] with N hN hY hρN
  have hGv:(D N).gain v=scaledGain χ h v:=by
    rw [hGain]
    change scaledGain χ h (clip a v v)=_
    rw [VisitTerminalWindowTotalize.clip_eq eV]
  have hGp:(D N).gain p=scaledGain χ h p:=by
    rw [hGain]
    change scaledGain χ h (clip a v p)=_
    rw [VisitTerminalWindowTotalize.clip_eq eP]
  have hG₁:(D N).gain v≤1:=by
    by_contra! H
    have hs:1≤(D N).gain v^2:=one_le_pow₀ H.le
    have hp₁:=((hReg N).chart.bounds eV).1
    linarith
  have hLo:=VisitTerminalNativeSameLowerRead.actual (ρ N) C (D N) (scaledGain χ h) (hReg N) hp
    hGv hGp hG₁ (hHigh N)
  obtain ⟨ipay,iq⟩:=VisitTerminalIdentityLowerPayIntegrable.actual (D N) (hReg N) hv hp (hId N) (hPay N)
  let F₁:=fun z:X×X=>q N z+(D N).pay v p z
  have hF₁:Integrable F₁ (((ρ N).prod γ).map (fun z:(X×K)×X=>(z.1.1,s • C z.1+sqrt (1-s^2) • z.2))):=
    hLo ▸ iq.add ipay
  have hrho:ρ N=densityLaw ((volume:Measure X).prod (volume:Measure K)) (gN N):=
    hρN.trans (df N)
  have mKy:Ky N=(ρ N).fst:=Kernel.map_apply _ measurable_fst N
  have hObs:=VisitTerminalNativeLowerObservationFubini.actual (ρ N) (gN N) (rf N).2.1 hrho C (r N)
    hσ (fun y k=>(hRow y N k).2) F₁ hF₁
  have iSum:Integrable (fun z:X×X=>∑j:Fin d,raw j ((z.1,N),z.2)) ((Ky N).prod m):=
    integrable_finsetSum Finset.univ fun j _=>hN j
  rw [integral_prod _ iSum]
  have allN:∀ᵐ y∂Ky N,∀j:Fin d,Integrable (fun o:X=>raw j ((y,N),o)) m:=
    ae_all_iff.2 (fun j=>(hN j).prod_right_ae)
  have ee:∀ᵐ y∂Ky N,(∫o:X,∑j:Fin d,raw j ((y,N),o) ∂m)=
      ∫o,F₁ (y,o) ∂observation (prior N y) (r N) b χ p h:=by
    filter_upwards [allN,hY] with y hJ hy
    rw [integral_finsetSum Finset.univ (fun j _=>hJ j)]
    simp only [raw,m,integral_const_mul,←Finset.mul_sum]
    exact hy
  calc
    _=∫y:X,(∫o,F₁ (y,o) ∂observation (prior N y) (r N) b χ p h) ∂Ky N:=integral_congr_ae ee
    _=∫z,F₁ z ∂retainedLower (D N).μ (time (D N).gain v p):=by rw [mKy,hLo];exact hObs.2
    _=direct N+(D N).E v p:=integral_add iq ipay
end
end ColdStartV13.VisitTerminalActualFixedHWholeSigned
#print axioms ColdStartV13.VisitTerminalActualFixedHWholeSigned.actual
