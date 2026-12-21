import ColdStartV13.VisitTerminalTrueFixedNWindowScores
import ColdStartV13.VisitTerminalBetaNativeObservedWindowMatch
import ColdStartV13.VisitTerminalBetaNativeWindowMomentumGauge
import ColdStartV13.VisitTerminalOriginalSideOrder
import ColdStartV13.VisitTerminalPhysicalSideSlice

namespace ColdStartV13.VisitTerminalBetaOriginalWindowCanonicalGauge
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir ncol rho dirs)
open ColdStartV13.VisitTerminalImpulseFiber (rank physical)
open ColdStartV13.VisitTerminalNativeLikelihood (bc)
open ColdStartV13.VisitTerminalFrozenSide (Z pair)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalActualCompactGain (chart)
open ColdStartV13.VisitScaledPrecisionGain (scaledGain)
open ColdStartV13.VisitTerminalFixedNPhysicalRead (fixedRead)
open ColdStartV13.VisitTerminalOriginalSideOrder (order)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.HeatEquation (prefactor)
open scoped ContDiff
noncomputable section

/-- Actual fixed-N lower-window logs inherit positivity, smoothness and a
single explicit full-law momentum derivative of the exact original
physical observed density. No additional fixed-N analytic premise. -/
theorem actual {m d : ℕ}
    (η : Fin m→ℝ) (i : Fin m) (hη : ∑j,(η j)^2≤1/128)
    {h p : ℝ} (hh : 0≤h) (hh₁ : h≤1/10) (hp : 10≤p) (hw : h*(p+2)≤3/2)
    (J : Space d→ℝ) (hJ : ContDiff ℝ 2 J) :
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
    let M₀ := ((volume : Measure X).prod volume).prod (volume : Measure V)
    ∀(ρ : Measure ((X×X)×V)) (g : (X×X)×V→ℝ),
      ρ=densityLaw M₀ g → ContDiff ℝ ω g → TameRatio g 1 → (∀x,0<g x) →
      (∀j,∃B≥0,∃r:ℕ,∀x,‖iteratedFDeriv ℝ j g x‖≤B*(1+‖x‖)^r*g x) →
      ∀a>0, let F := fun x : (X×X)×X=>a*
        (∫y : V,g (x.1,y)*exp (-‖x.2-D (x.1,y)‖^2/(2*σ^2)))
      ContDiff ℝ ∞ F → (∀z,0<F z) →
      let g₀ := g ∘ (order.symm : X×(X×V)→(X×X)×V)
      let M := fun N : X=>∫z : X×V,g₀ (N,z) ∂((volume : Measure X).prod (volume : Measure V))
      let gN := fun N z=>g₀ (N,z)/M N
      let C := fixedRead n e l hn χ h
      let T := (chart C s).symm
      let mass := fun N (z : X×X)=>∫k : V,pairDensity (gN N) (T (z,k))
      let q := log (prefactor X (1-s^2)/(prefactor X 1)^2)
      let L := fun N (z : X×X)=>log (mass N z)+J z.1+‖z.2‖^2/2+q
      let K := fun z : (X×X)×X=>log (F z)+J z.1.1+‖z.2‖^2/2
      let W := fun z=> (InnerProductSpace.toDual ℝ X).symm
        ((fderiv ℝ K z).comp (ContinuousLinearMap.inr ℝ (X×X) X))
      (∀N z,0<mass N z) ∧ (∀N,ContDiff ℝ 2 (L N)) ∧ ContDiff ℝ 2 K ∧
        Continuous W ∧ ∀y N o,W ((y,N),o)=momScore (L N) (y,o) := by
  intro X n hn V A e l χ b σ s R D M₀ ρ g hρ hg ht hpos hJets a ha F hF hP g₀ M gN C T mass q L K W
  have hRel : VisitTerminalSignedNativeNumerator.Relative g g := by
    intro j
    exact hJets j
  obtain ⟨_,hg₀,ht₀,hRel₀,_,_⟩:=VisitTerminalOriginalSideOrder.actual ρ g hρ hg ht hpos hRel
    g (hg.of_le (by simp)) hRel
  have hNorm (N : X) : 0<M N ∧ TameRatio (gN N) 1 := by
    have hTmp := VisitTerminalPhysicalSideSlice.actual g₀ hg₀ ht₀ g₀ (hg₀.of_le (by simp)) hRel₀ N
    exact ⟨hTmp.1,hTmp.2.2.1⟩
  have hPosN (N : X) (z : X×V) : 0<gN N z := div_pos (hpos _) (hNorm N).1
  obtain ⟨hV,hs,hGeo⟩:=VisitTerminalFixedNReadDirection.actual (d:=d) η i hη hh hh₁ hp hw
  have hσ : σ^2=var b χ p h := sq_sqrt hV.le
  let c := fun N : X=>(a/prefactor X (var b χ p h))*
    (prefactor X (var b χ p h)*M N/prefactor X 1)
  have hMatch (y N : X) :
      0<c N ∧ ∀o,F ((y,N),o)=c N*mass N (y,o) := by
    let R₀ := fun k : V=>(VisitTerminalFixedNReadDirection.read n e hn (N,k),
      VisitTerminalFixedNReadDirection.read n (e-l) hn (N,k))
    have hCR (k : V) : s • C (y,k)=b • ((R₀ k).1+h • (R₀ k).2) := (hGeo y N k).2
    have hDR (k : V) : D ((y,N),k)=b • ((R₀ k).1+h • (R₀ k).2) := by
      change center b h (pair e l (A.symm ((y,N),k)))=center b h (R₀ k)
      rw [(hGeo y N k).1]
    obtain ⟨hc,he,_⟩:=VisitTerminalBetaNativeObservedWindowMatch.actual g D C R₀ y N ha
      (hNorm N).1 hV hs hCR hDR (hNorm N).2 (hPosN N)
    refine ⟨hc,?_⟩
    intro o
    change a*(∫k : V,g ((y,N),k)*exp (-‖o-D ((y,N),k)‖^2/(2*σ^2)))=c N*mass N (y,o)
    rw [hσ]
    exact he o
  obtain ⟨hMass,hL,hK,hW,he⟩:=VisitTerminalBetaNativeWindowMomentumGauge.actual
    F (hF.of_le (by simp)) hP J hJ mass c (fun _=>q)
    (fun N=>(hMatch 0 N).1) (fun N y o=>(hMatch y N).2 o)
  exact ⟨hMass,hL,hK,hW,fun y N o=>(he y N o).symm⟩

end
end ColdStartV13.VisitTerminalBetaOriginalWindowCanonicalGauge
#print axioms ColdStartV13.VisitTerminalBetaOriginalWindowCanonicalGauge.actual
