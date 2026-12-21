import ColdStartV13.VisitTerminalBetaScheduledHaar
import ColdStartV13.VisitTerminalBetaEntropySamePhysicalLaw

namespace ColdStartV13.VisitTerminalBetaScheduledSignedHaar
open Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNativeAncestralDensity (State vol reindex)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitTerminalUnitTaggedDensity (inputLaw)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir ncol rho dirs)
open ColdStartV13.VisitTerminalBetaFullNativeB0Law (X)
open ColdStartV13.VisitTerminalComplementLift (lift)
open ColdStartV13.VisitComplementCoordinates (Complement)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw logRatio)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open scoped ENNReal
open ColdStartV13.VisitTerminalBetaGaussianJet (center var varDeriv rate)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
noncomputable section
variable {p d : ℕ} {q L : ℝ}

/-- Native scheduled Hrow's exact signed density derivative and finite
relative entropy, on the original finite β read and unchanged old
β=1 full-array witness. No CE velocity equality is asserted here. -/
theorem actual
    (F : ComparisonTableTree.Frame p q L (Space d))
    (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep time nw : ℕ)
    (hp : 1≤p) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge p))
    (ζ : Fin (paddedRows p (depth+1) nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    (C : State d ((physicalCount p depth+nw)+1) ≃ State d ((physicalCount p depth+nw)+1))
    (f : State d ((physicalCount p depth+nw)+1)→ℝ) (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀x,0<f x) (ht : TameRatio f 1) :
    let E := X d
    let m := physicalCount p depth+nw
    let hcount : (paddedRows p (depth+1) nw g₁ g₂).length=m :=
      paddedRows_length p (depth+1) nw g₁ g₂
    let hh := congrArg (·+1) hcount
    let μ := reindex hh (inputLaw F depth ξ history jstep (depth+1) nw time g₁ g₂ paths ζ)
    let B := (μ.map C).prod (stdGaussian E)
    let μ₀ := B.map (VisitTerminalBetaFullNativeB0Law.pack m d)
    let η : Fin m→ℝ := fun i=>reduced (paddedCoeff p (depth+1) nw g₁ g₂) ζ (i.cast hcount.symm)
    let i : Fin m := ⟨0,by dsimp [m,physicalCount];omega⟩
    let n := ncol η i
    let e := act η
    let l := ldir η
    let χ := (rho η)⁻¹ ^ 2
    let Q := lift (J:=Fin d) n
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let K := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    let T := fun b (x : (E×ColdStartV13.VisitTerminalBPPaddedMomentum.New m d)×E)=>
      ((x.1.1,Q.adjoint x.1.2),center ((lift (J:=Fin d) e).adjoint x.1.2,
        (lift (J:=Fin d) (e-l)).adjoint x.1.2) b+sqrt (var χ b) • x.2)
    IsProbabilityMeasure (μ.map C) →
    (μ.map C=densityLaw (vol d (m+1)) f) →
    ∀ g₀ : (E×E)×E→ℝ,TameRatio g₀ 1 →
    ∃ g : (E×E)×Complement Q→ℝ, ∃ Z : Complement Q→L[ℝ](E×E), TameRatio g 1 ∧
      let ρ := fun t (w : (E×E)×E)=>∫ y,density k K χ t (Z y) w.2*g (w.1,y) ∂volume
      let δ := fun t (w : (E×E)×E)=>∫ y,density k K χ t (Z y) w.2*
        (rate χ t (Z y) w.2+k*varDeriv χ t/(var χ t))*g (w.1,y) ∂volume
      let mc := ((volume : Measure E).prod volume).prod volume
      let H := fun b=>klDiv ((μ₀.prod (stdGaussian E)).map (T b)) (densityLaw mc g₀)
      ∀ b:ℝ,b≠0→0<var χ b →
        H b≠⊤ ∧ HasDerivAt (fun v=>(H v).toReal)
          (∫ w,δ b w*logRatio (ρ b) g₀ w ∂mc) b := by
  intro E m hcount hh μ B μ₀ η i n e l χ Q k K T hProb hOld g₀ hg₀
  let ν : Measure (E×E) := (volume : Measure E).prod volume
  let : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hν : HasGaussianMass ν := VisitTerminalBetaGaussianMassMeasure.prod _ _
    VisitTerminalBetaGaussianMassMeasure.haar VisitTerminalBetaGaussianMassMeasure.haar
  obtain ⟨g,Z,htg,hLaw⟩ :=
    VisitTerminalBetaScheduledHaar.actual F depth ξ history jstep time nw hp
      g₁ g₂ paths ζ hζ₀ hζ₁ C f hf hf₀ ht hProb hOld
  refine ⟨g,Z,htg,?_⟩
  intro ρ δ mc H b hb hv
  exact VisitTerminalBetaEntropySamePhysicalLaw.actual
    (μ₀.prod (stdGaussian E)) T ν hν g htg Z g₀ hg₀ χ hb hv
    (fun t ht hv=>(hLaw t ht hv).1)

end
end ColdStartV13.VisitTerminalBetaScheduledSignedHaar
#print axioms ColdStartV13.VisitTerminalBetaScheduledSignedHaar.actual
