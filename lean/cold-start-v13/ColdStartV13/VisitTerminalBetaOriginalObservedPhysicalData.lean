import ColdStartV13.VisitTerminalBetaNativeObservedMass
import ColdStartV13.VisitTerminalTrueFixedNWindowScores

namespace ColdStartV13.VisitTerminalBetaOriginalObservedPhysicalData
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir ncol rho dirs)
open ColdStartV13.VisitTerminalImpulseFiber (rank physical)
open ColdStartV13.VisitTerminalNativeLikelihood (bc)
open ColdStartV13.VisitTerminalFrozenSide (Z side pair)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_pos)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open scoped ContDiff
noncomputable section

/-- Construct the full positive smooth Haar density on the literal
original (Y,N,O_h) bank. The old analytic split density, its physical
linear mean, and both original independent Gaussian samples are kept
unchanged for the fixed-N and signed-beta uses of this single law. -/
theorem actual {m d : ℕ} (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (f : State d (m+1)→ℝ) (hμ : μ=densityLaw (vol d (m+1)) f)
    (hf : ContDiff ℝ ω f) (hf₀ : ∀x,0<f x) (ht : TameRatio f 1)
    (k : ℕ→ℕ) (hJet : ∀j,∃D≥0,∀x,‖iteratedFDeriv ℝ j f x‖≤D*(1+‖x‖)^(k j)*f x)
    (η : Fin m→ℝ) (i : Fin m) (hη : ∑j,(η j)^2≤1/128)
    {h p : ℝ} (hh : 0≤h) (hh₁ : h≤1/10) (hp : 10≤p) (hw : h*(p+2)≤3/2) :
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
    let γ := stdGaussian X
    let R := (pair (d:=d) e l).comp A.symm.toContinuousLinearMap
    let D := b • ((fst ℝ X X).comp R+h • (snd ℝ X X).comp R)
    let H := fun z : Z m d×X=>(side n z.1,center b h (pair e l z.1)+σ • z.2)
    let M₀ := ((volume : Measure X).prod volume).prod (volume : Measure V)
    let M₁ := ((volume : Measure X).prod volume).prod (volume : Measure X)
    ∃c>0, let g := fun z=>pairDensity f (A.symm z)*c
      (μ.prod γ).map A=densityLaw M₀ g ∧ ContDiff ℝ ω g ∧ TameRatio g 1 ∧ (∀x,0<g x) ∧
      (∀j,∃B≥0,∃r:ℕ,∀x,‖iteratedFDeriv ℝ j g x‖≤B*(1+‖x‖)^r*g x) ∧
      ∃a>0, let F := fun x : (X×X)×X=>a*
        (∫y : V,g (x.1,y)*exp (-‖x.2-D (x.1,y)‖^2/(2*σ^2)))
      ((μ.prod γ).prod γ).map H=densityLaw M₁ F ∧
      ContDiff ℝ ∞ F ∧ (∀x,0<F x) ∧
      ∀j,∃B≥0,∃r:ℕ,∀x,‖iteratedFDeriv ℝ (j+1) (log ∘ F) x‖≤B*(1+‖x‖)^r := by
  intro X n hn V A e l χ b σ γ R D H M₀ M₁
  obtain ⟨c,hc,hA,hT,hG,hR,hSide⟩ :=
    VisitTerminalNativeImpulseEnvelope.actual η i hη μ f hμ hf hf₀ ht k hJet
  let g := fun z : (X×X)×V=>pairDensity f (A.symm z)*c
  have hg (z : (X×X)×V) : 0<g z :=
    mul_pos (mul_pos (hf₀ _) (stdDensity_pos _)) hc
  have hV : 0<var b χ p h :=
    (VisitTerminalFixedNReadDirection.actual (d:=d) η i hη hh hh₁ hp hw).1
  have hσ : 0<σ := sqrt_pos.mpr hV
  choose B hB r hBounds using hR
  let ρ := (μ.prod γ).map A
  have hA₀ : ρ=densityLaw M₀ g := hA
  let : M₀.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : M₁.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨a,ha,hLaw,hF,hP,hL⟩ := VisitTerminalBetaNativeObservedMass.actual
    ρ M₀ M₁ g hA₀ hG hg hT r (fun j=>⟨B j,hB j,hBounds j⟩) D hσ
  refine ⟨c,hc,hA,hG,hT,hg,(fun j=>⟨B j,hB j,r j,hBounds j⟩),a,ha,?_,hF,hP,hL⟩
  let Q := fun z : ((X×X)×V)×X=>(z.1.1,D z.1+σ • z.2)
  let U := Prod.map A (id:X→X)
  have hQ : Measurable Q := by dsimp only [Q]; fun_prop
  have hU : Measurable U := A.continuous.measurable.prodMap measurable_id
  have hEq : Q ∘ U=H := by
    funext z
    have hSide₀ : (A z.1).1=side n z.1 := hSide z.1
    have hDA : D (A z.1)=center b h (pair e l z.1) := by
      change center b h (pair e l (A.symm (A z.1)))=center b h (pair e l z.1)
      rw [A.symm_apply_apply]
    change ((A z.1).1,D (A z.1)+σ • z.2)=_
    rw [hSide₀,hDA]
  have hMap : ((μ.prod γ).prod γ).map U=ρ.prod γ := by
    simpa only [U,ρ,Measure.map_id] using
      (Measure.map_prod_map (μ.prod γ) γ A.continuous.measurable
        (measurable_id : Measurable (id : X→X))).symm
  rw [←hEq,←Measure.map_map hQ hU,hMap]
  exact hLaw

end
end ColdStartV13.VisitTerminalBetaOriginalObservedPhysicalData
#print axioms ColdStartV13.VisitTerminalBetaOriginalObservedPhysicalData.actual
