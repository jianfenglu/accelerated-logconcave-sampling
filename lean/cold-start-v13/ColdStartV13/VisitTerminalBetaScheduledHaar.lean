import ColdStartV13.VisitTerminalBetaFullNativeB0Original
import ColdStartV13.VisitTerminalBetaOriginalFlatHaar
import ColdStartV13.VisitTerminalPaddedFrame

namespace ColdStartV13.VisitTerminalBetaScheduledHaar
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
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
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var varDeriv rate)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
noncomputable section
variable {p d : ℕ} {q L : ℝ}

/-- Same scheduled native β=1 tagged source, whole-tree array chart,
actual G₀ in its one reserved padded slot, and the true independent
G for the moving beta observation. Every coefficient in the exact
normalized density derivative is the literal sampled reduction;
the old law and score chart may not be independently replaced. -/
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
    ∃ g : (E×E)×Complement Q→ℝ, ∃ Z : Complement Q→L[ℝ](E×E), TameRatio g 1 ∧
      let ρ := fun t (w : (E×E)×E)=>∫ y,density k K χ t (Z y) w.2*g (w.1,y) ∂volume
      let δ := fun t (w : (E×E)×E)=>∫ y,density k K χ t (Z y) w.2*
        (rate χ t (Z y) w.2+k*varDeriv χ t/(var χ t))*g (w.1,y) ∂volume
      ∀ b:ℝ,b≠0→0<var χ b →
        ((μ₀.prod (stdGaussian E)).map (T b))=
          densityLaw (((volume : Measure E).prod volume).prod volume) (ρ b) ∧
          ∀w,HasDerivAt (fun t=>ρ t w) (δ b w) b := by
  intro E m hcount hh μ B μ₀ η i n e l χ Q k K T hProb hOld
  let : IsProbabilityMeasure (μ.map C) := hProb
  let : IsProbabilityMeasure B := inferInstance
  let P := VisitTerminalBetaFullNativeB0Law.pack m d
  let : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff P.continuous.measurable.aemeasurable).2 inferInstance
  have hη : ∑i,(η i)^2≤1/128 := by
    have heq : (∑i,(η i)^2)=∑j,(reduced (paddedCoeff p (depth+1) nw g₁ g₂) ζ j)^2 :=
      Fintype.sum_equiv (finCongr hcount.symm) _ _ (fun _=>rfl)
    rw [heq]
    exact (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass p (depth+1) nw hp g₁ g₂)
  obtain ⟨_,_,_,hln,hen,hn,_,_⟩ := dirs η i hη
  have hdn : inner ℝ (e-l) n=0 := by simp only [e,l,n,inner_sub_left,hen,hln,sub_self]
  obtain ⟨g,hg,hgC,hgp,hgT⟩ :=
    VisitTerminalBetaFullNativeB0Original.actual F depth ξ history jstep time nw g₁ g₂ paths ζ C f hf hf₀ ht hOld
  let ν := (volume : Measure E).prod (volume : Measure (ColdStartV13.VisitTerminalBPPaddedMomentum.New m d))
  let : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact VisitTerminalBetaOriginalFlatHaar.actual ν μ₀ g hg hgT n e (e-l) hn hen hdn χ

end
end ColdStartV13.VisitTerminalBetaScheduledHaar
#print axioms ColdStartV13.VisitTerminalBetaScheduledHaar.actual
