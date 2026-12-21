import ColdStartV13.VisitStackNativeCurvatureAddress

namespace ColdStartV13.VisitStackOriginalEndpointCurvature
open MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitAncestralStack ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackDiscreteCurvatureUnique
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackNativeReadAddress
open ColdStartV13.VisitStackNativeCurvatureAddress
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
open ColdStartV13.VisitMeanForceLeafDirection (leafCenter)
open ColdStartV13.VisitFreshLocalRows
noncomputable section
variable {d p depth : ℕ} {q L : ℝ}
local notation "X" => V (Fin d)

/-- The last observed row can be at any of its local box times and
any permitted signed gain. Its entering native cube is the same
original raw cube; the terminal coefficients only change the final
center/output, not the primitive input at this edge. -/
theorem actual {F : Frame p q L X} {i : Clock p} {l : List (Clock p)}
    {R : Radii l.length} {P : Program X l.length}
    (hP : LiteralChronology (depth:=depth) F i l R P)
    (hR : unitRadii R) (j : Clock p)
    (r : ℝ) (hr : 0<r) (hr₁ : r≤1) (hRad : r=radius q i l)
    (a b : ℝ) (f : X×(X×X)→X×X)
    (μ : Measure X) (u : Times) (g₁ g₂ : ℝ) (z : Input p (depth+1) d) (v : X)
    (hParent : leafCenter P z.1.1 (unpack (rawTrace g₁ g₂ i z l))=rawCenter F g₁ g₂ i l z)
    {H : Reads X (l.length+1)→X→ℝ} (hD : DiscreteH F μ (.append R r hr) H) :
    H (nativeRead (.append R r hr) (.block P a b f)
        (z.1.1,unpack (rawTrace g₁ g₂ i z (j::l)))) v =
      rawEnergy F μ i u g₁ g₂ z v (j::l) := by
  rw [discreteH_unique F μ hD (isGram F μ u (.append R r hr) ⟨hR,hr₁⟩),
    at_address (j:=j) r hr a b f g₁ g₂ z hParent,from_chronology hP]
  subst r
  simp only [gram,rawEnergy,at_physicalReads hP hR μ u g₁ g₂ z v]

end
end ColdStartV13.VisitStackOriginalEndpointCurvature
#print axioms ColdStartV13.VisitStackOriginalEndpointCurvature.actual
