import ColdStartV13.VisitTerminalBetaFullNativeB0Law
import ColdStartV13.VisitTerminalUnitTaggedDensity

namespace ColdStartV13.VisitTerminalBetaFullNativeB0Original
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.VisitTerminalUnitTaggedDensity (inputLaw)
open ColdStartV13.VisitTerminalBetaFullNativeB0Law (X)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section

/-- Apply the existing β=1 true postchart density of the original
tagged whole-tree draw; retain the same original Y and all its
transformed auxiliaries and append only the actual independent G₀. -/
theorem actual {p d : ℕ} {q L : ℝ}
    (F : ComparisonTableTree.Frame p q L (ColdStartV13.VisitArrayConditioning.Space d))
    (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep time nw : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge p))
    (ζ : Fin (paddedRows p (depth+1) nw g₁ g₂).length→ℝ)
    (C : State d ((physicalCount p depth+nw)+1) ≃ State d ((physicalCount p depth+nw)+1))
    (f : State d ((physicalCount p depth+nw)+1)→ℝ) (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀x,0<f x) (ht : TameRatio f 1) :
    let hh := congrArg (·+1) (paddedRows_length p (depth+1) nw g₁ g₂)
    let μ := ColdStartV13.VisitNativeAncestralDensity.reindex hh
      (inputLaw F depth ξ history jstep (depth+1) nw time g₁ g₂ paths ζ)
    let m := physicalCount p depth+nw
    let P := VisitTerminalBetaFullNativeB0Law.pack m d
    (μ.map C=densityLaw (vol d ((physicalCount p depth+nw)+1)) f) →
    ∃ g : X d×New m d→ℝ,
      (((μ.map C).prod (stdGaussian (X d))).map P)=
        densityLaw ((volume : Measure (X d)).prod volume) g ∧
      ContDiff ℝ 2 g ∧ (∀x,0<g x) ∧ TameRatio g 1 := by
  intro hh μ m P hLaw
  let m₀ := vol d ((physicalCount p depth+nw)+1)
  let : m₀.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact (VisitTerminalBetaFullNativeB0Law.actual m₀ (μ.map C) f hLaw hf hf₀ ht).2

end
end ColdStartV13.VisitTerminalBetaFullNativeB0Original
#print axioms ColdStartV13.VisitTerminalBetaFullNativeB0Original.actual
