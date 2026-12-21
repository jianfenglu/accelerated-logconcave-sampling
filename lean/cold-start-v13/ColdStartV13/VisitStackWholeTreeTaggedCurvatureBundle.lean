import ColdStartV13.VisitStackWholeTreeRestriction
import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitStackOriginalEndpointCurvature
import ColdStartV13.VisitStackOriginalTaggedEndpoint

namespace ColdStartV13.VisitStackWholeTreeRawArrayRead
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitAncestralStack ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitStackProgramRoutes (Array unpack)
open ColdStartV13.VisitStackTapeIso (splitCLM split_second)
open ColdStartV13.VisitNativeChronologicalBridge (selectPair selectArray select_pair)
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "S" => State d (M p h)

/-- The tested chronological array read at a genuine native raw point
is the exact original algorithmic trace. This deterministic equality
does not replace the law on the full raw array. -/
theorem actual (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length≤h) (g₁ g₂ : ℝ) (y : S) :
    let r := fullSlots i hi l hl
    let z := draw g₁ g₂ (pack p h d y)
    selectArray r y.2=unpack (rawTrace g₁ g₂ i z l) := by
  intro r z
  have hP : r.pack y=rawTrace g₁ g₂ i z l :=
    VisitStackWholeTreeNativeRestriction.pack_draw i hi l hl g₁ g₂ y
  have hQ : selectPair r y=(y.1,selectArray r y.2) :=
    select_pair r y.1 y.2
  have hA : (selectPair r y).2=unpack (r.pack y) :=
    split_second l.length (r.pack y)
  exact (congrArg (fun u : X×Array X l.length=>u.2) hQ).symm.trans
    (hA.trans (congrArg (unpack (E:=X)) hP))

end
end ColdStartV13.VisitStackWholeTreeRawArrayRead
#print axioms ColdStartV13.VisitStackWholeTreeRawArrayRead.actual

namespace ColdStartV13.VisitStackWholeTreeTaggedCurvatureRead
open MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackArrayScale (unitRadii)
open ColdStartV13.VisitStackProgramRoutes (Reads unpack)
open ColdStartV13.VisitAncestralStack (rawTrace)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.VisitStackNativeCurvatureAddress (rawEnergy)
open ColdStartV13.VisitNativeChronologicalBridge (selectArray)
open ColdStartV13.VisitFreshLocalRows (Times)
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => State d (M p h)

/-- The tested native row Hessian on one full ambient raw point is
the original chronological discrete bank at its literal physical
address; the last signed pair keeps exactly its original ancestry. -/
theorem actual {F : Frame p q L X} (i k : Clock p) (hi : i∈rootIndices p)
    (l : List (Clock p)) (hl : l.length+1≤h)
    (R : Radii (l.length+1)) (P : Program X (l.length+1))
    (hTag : TaggedEndpoint (depth:=h) F i l R P) (hR : unitRadii R)
    (μ : Measure X) (u : Times) (g₁ g₂ : ℝ) (y : S) (v : X)
    (K : Reads X (l.length+1)→X→ℝ) (hK : DiscreteH F μ R K) :
    let r := fullSlots i hi (k::l) hl
    let z := draw g₁ g₂ (pack p h d y)
    K (nativeRead R P (y.1,selectArray r y.2)) v=
      rawEnergy F μ i u g₁ g₂ z v (k::l) := by
  intro r z
  have hTrace := VisitStackWholeTreeRawArrayRead.actual i hi (k::l) hl g₁ g₂ y
  have hy : y.1=z.1.1 := rfl
  change selectArray r y.2=unpack (rawTrace g₁ g₂ i z (k::l)) at hTrace
  rw [hTrace,hy]
  cases hTag with
  | append hP τ hτ a b f hRad hParent =>
    exact VisitStackOriginalEndpointCurvature.actual hP hR.1 k τ hτ hR.2 hRad a b f
      μ u g₁ g₂ z v (hParent g₁ g₂ z) hK

end
end ColdStartV13.VisitStackWholeTreeTaggedCurvatureRead
#print axioms ColdStartV13.VisitStackWholeTreeTaggedCurvatureRead.actual
