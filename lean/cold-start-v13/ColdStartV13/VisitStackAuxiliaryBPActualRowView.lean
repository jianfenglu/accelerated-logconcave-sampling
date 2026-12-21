import ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag
import ColdStartV13.VisitStackAuxiliaryBPNativeLaw

namespace ColdStartV13.VisitStackAuxiliaryBPActualRowView
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG rayPath)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (insertPair rowVec)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open scoped BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The physical local hatted mark as a function of the actual B_p
observation. The raw variable is the inverse of the same ambient C
behind its density, so it preserves the full-tree raw ancestry. -/
def localView (C : Data d) (w : N C.p h) (g₁ g₂ : ℝ)
    (E : State d (M C.p h)≃State d (M C.p h))
    (θ : X→B≃ᵐB) (term : Bool) (raw : State d (M C.p h)→ℝ)
    (v : ColdStartV13.VisitTerminalActualUpperLaw.Block d (physicalCount C.p h+size C.p h)) :
    V (Option Bool×Fin d) :=
  let x := E.symm (ColdStartV13.VisitTerminalActualUpperLaw.unpack v)
  let t := draw g₁ g₂ (ColdStartV13.VisitTerminalFullArrayPack.pack C.p h d x)
  let a := (centerRay C.frame g₁ g₂ w.val t,actualW w.val t,actualG g₁ g₂ w.val t)
  let K := (fderiv ℝ raw x).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))
  rowVec C (radius C.q w.val.2.1 (rayPath w.val)) term θ a (K.comp (insertPair w))

/-- Start at the literal raw compact array and read the same B_p
observed point through C. The native local read and the raw covector
in its mark reduce to exactly their original, unobserved coordinates. -/
theorem at_chart (C : Data d) (w : N C.p h) (g₁ g₂ : ℝ)
    (E : State d (M C.p h)≃State d (M C.p h))
    (θ : X→B≃ᵐB) (term : Bool) (raw : State d (M C.p h)→ℝ)
    (x : State d (M C.p h)) :
    let t := draw g₁ g₂ (ColdStartV13.VisitTerminalFullArrayPack.pack C.p h d x)
    let a := (centerRay C.frame g₁ g₂ w.val t,actualW w.val t,actualG g₁ g₂ w.val t)
    let K := (fderiv ℝ raw x).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))
    localView C w g₁ g₂ E θ term raw
      (ColdStartV13.VisitTerminalActualUpperLaw.pack (E x))=
      rowVec C (radius C.q w.val.2.1 (rayPath w.val)) term θ a (K.comp (insertPair w)) := by
  intro t a K
  have hc : ColdStartV13.VisitTerminalActualUpperLaw.unpack
      (ColdStartV13.VisitTerminalActualUpperLaw.pack (E x))=E x :=
    (ColdStartV13.VisitTerminalActualUpperLaw.equiv d (physicalCount C.p h+size C.p h)).left_inv (E x)
  rw [localView]
  rw [hc,E.symm_apply_apply]

end
end ColdStartV13.VisitStackAuxiliaryBPActualRowView
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualRowView.at_chart
