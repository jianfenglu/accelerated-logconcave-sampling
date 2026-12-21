import ColdStartV13.VisitTerminalBetaOriginalWindowRepresentative
import ColdStartV13.VisitTerminalOriginalObservedScoreTests
import ColdStartV13.VisitTerminalNativeWholeScoreVectorProjection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

namespace ColdStartV13.VisitTerminalBetaOriginalWindowRawMomentum
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir ncol rho dirs)
open ColdStartV13.VisitTerminalImpulseFiber (rank physical)
open ColdStartV13.VisitTerminalNativeLikelihood (bc)
open ColdStartV13.VisitTerminalFrozenSide (Z pair side)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_pos)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalActualCompactGain (chart)
open ColdStartV13.VisitScaledPrecisionGain (scaledGain)
open ColdStartV13.VisitTerminalFixedNPhysicalRead (fixedRead)
open ColdStartV13.VisitTerminalOriginalSideOrder (order)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.HeatEquation (prefactor)
open scoped ContDiff ENNReal
noncomputable section

/-- Discharge the actual original lower momentum score tests by the
literal full positive observed density and same fixed-N window, then pay
its whole raw fourth by conditional contraction of the old native marks.
No separately chosen conditional score or uniform N-moment bound. -/
theorem actual {m d : ℕ} (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (hm : HasMoment μ) (f : State d (m+1)→ℝ) (hμ : μ=densityLaw (vol d (m+1)) f)
    (hf : ContDiff ℝ 2 f) (hf₀ : ∀x,0<f x) (h4 : fourth μ f≠⊤)
    (η : Fin m→ℝ) (i : Fin m) (hη : ∑j,(η j)^2≤1/128)
    {h p : ℝ} (hh : 0≤h) (hh₁ : h≤1/10) (hp : 10≤p) (hw : h*(p+2)≤3/2)
    (J : Space d→ℝ) (hJ : ContDiff ℝ 2 J) {L₀ : NNReal}
    (hJK : LipschitzWith L₀ (gradient J)) {c : ℝ} (hc : 0<c) :
    let X := Space d
    let n := ncol η i
    let hn : inner ℝ n n=1 := (dirs η i hη).2.2.2.2.2.1
    let V := Space (rank d n)
    let A := (bc m d).trans (physical n hn)
    let e := act η
    let l := ldir η
    let χ := (rho η)⁻¹^2
    let b := gain p
    let σ := sqrt (var b χ p h)
    let s := scaledGain χ h p
    let R := (pair (d:=d) e l).comp A.symm.toContinuousLinearMap
    let D := b • ((fst ℝ X X).comp R+h • (snd ℝ X X).comp R)
    let γ := stdGaussian X
    let τ := μ.prod γ
    let ν := τ.prod γ
    let H := fun z : Z m d×X=>(side n z.1,center b h (pair e l z.1)+σ • z.2)
    let g := fun z=>pairDensity f (A.symm z)*c
    let M₀ := ((volume : Measure X).prod volume).prod (volume : Measure V)
    τ.map A=densityLaw M₀ g → ContDiff ℝ ω g → TameRatio g 1 →
    (∀j,∃B≥0,∃r:ℕ,∀x,‖iteratedFDeriv ℝ j g x‖≤B*(1+‖x‖)^r*g x) →
    ∀a>0, let F := fun x : (X×X)×X=>a*
      (∫y : V,g (x.1,y)*exp (-‖x.2-D (x.1,y)‖^2/(2*σ^2)))
    ContDiff ℝ ∞ F → (∀z,0<F z) →
    let g₀ := g ∘ (order.symm : X×(X×V)→(X×X)×V)
    let M := fun N : X=>∫z : X×V,g₀ (N,z) ∂((volume : Measure X).prod (volume : Measure V))
    let gN := fun N z=>g₀ (N,z)/M N
    let T := (chart (fixedRead n e l hn χ h) s).symm
    let den := fun N (z : X×X)=>∫k : V,pairDensity (gN N) (T (z,k))
    let L := fun N (z : X×X)=>log (den N z)+J z.1+‖z.2‖^2/2+
      log (prefactor X (1-s^2)/(prefactor X 1)^2)
    let Z₀ := fun z : Z m d×X=>momentum f l z.1.1+(1+h) • momentum f (e-l) z.1.1
    ∃w : (X×X)×X→X, Continuous w ∧ (∀y N o,w ((y,N),o)=momScore (L N) (y,o)) ∧
      (fun z=>w (H z))=ᵐ[ν] (fun z=>b • ν[Z₀|MeasurableSpace.comap H inferInstance] z) ∧
      MemLp (fun z=>w (H z)) 4 ν := by
  intro X n hn V A e l χ b σ s R D γ τ ν H g M₀ hA hg ht hJets a ha F hF hP g₀ M gN T den L Z₀
  have hg₀ (z : (X×X)×V) : 0<g z := mul_pos (mul_pos (hf₀ _) (stdDensity_pos _)) hc
  have hRel : VisitTerminalSignedNativeNumerator.Relative g g := fun j=>hJets j
  obtain ⟨hDen,hL,w,hW,wEq⟩:=VisitTerminalBetaOriginalWindowRepresentative.actual
    η i hη hh hh₁ hp hw J hJ (τ.map A) g hA hg ht hg₀ hJets a ha hF hP
  have hScalar := VisitTerminalOriginalScorePosteriorRead.actual μ f hf hf₀ η i hη hc J hJ
    hh hh₁ hp hw hA hg ht hRel hDen (fun N=>(hL N).differentiable (by norm_num))
  obtain ⟨_,hwCE,_⟩:=VisitTerminalScoreTestsToVectorCE.actual μ hm f hf hf₀ h4 hμ η i hη J hJ hJK
    hh hh₁ hp hw L (fun q=>hScalar.mono (fun yn hyo o=>hyo q o))
  have he : (fun z=>w (H z))=ᵐ[ν] (fun z=>b • ν[Z₀|MeasurableSpace.comap H inferInstance] z) := by
    have hE : (fun z=>w (H z))=ᵐ[ν]
        (fun z=>momScore (L (H z).1.2) ((H z).1.1,(H z).2)) :=
      ae_of_all _ (fun z=>wEq (H z).1.1 (H z).1.2 (H z).2)
    exact hE.trans hwCE
  have hOld := (VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 J hJK).1
  have h4Z : MemLp Z₀ 4 ν :=
    ((((hOld l).2.add ((hOld (e-l)).2.const_smul (1+h))).comp_fst γ).comp_fst γ)
  have hCE : MemLp (ν[Z₀|MeasurableSpace.comap H inferInstance]) 4 ν :=
    MemLp.condExp (by norm_num) h4Z
  exact ⟨w,hW,wEq,he,(hCE.const_smul b).ae_eq he.symm⟩

end
end ColdStartV13.VisitTerminalBetaOriginalWindowRawMomentum
#print axioms ColdStartV13.VisitTerminalBetaOriginalWindowRawMomentum.actual
