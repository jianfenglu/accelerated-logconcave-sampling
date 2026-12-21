import ColdStartV13.VisitMeanForceAncestralLiteralChronology
import ColdStartV13.VisitStackPhysicalJetField

namespace ColdStartV13.VisitStackNativeReadAddress
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackRawObservedEquation ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackPhysicalJetField
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
open ColdStartV13.VisitMeanForceLeafDirection (leafCenter)
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
noncomputable section
variable {d p depth : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)

/-- The literal simultaneous linear routes for a single native chart. -/
theorem routed_eq {n : ℕ} (R : Radii n) (P : Program E n) (x : E) (a : Array E n) :
    nativeRead R P (x,a)=readInputs (scaled R P) x (forward R a)
      (forward R (observedArray P (x,a))) := by
  change Lx (scaled R P) x+La (scaled R P) (forward R a)+
    Lb (scaled R P) (forward R (observedArray P (x,a)))=_
  exact (routed_exact (scaled R P) x (forward R a)
    (forward R (observedArray P (x,a)))).symm

/-- The root stays in its original units; a local read takes the
observed ancestor's actual center and exactly one radius on its raw pair. -/
theorem append_eq {n : ℕ} (R : Radii n) (P : Program E n) (r : ℝ) (hr : 0<r)
    (a b : ℝ) (f : E×(E×E)→E×E) (x : E) (z : Array E n) (w : E×E) :
    nativeRead (.append R r hr) (.block P a b f) (x,(z,w)) =
      (nativeRead R P (x,z),(leafCenter P x z,r • w)) := by
  have hOuter := routed_eq (.append R r hr) (.block P a b f) x (z,w)
  change nativeRead (.append R r hr) (.block P a b f) (x,(z,w)) =
    (readInputs (scaled R P) x (forward R z) (forward R (observedArray P (x,z))),
      (center (scaled R P) (pack x (forward R (observedArray P (x,z)))),r • w)) at hOuter
  have hCenter : center (scaled R P) (pack x (forward R (observedArray P (x,z)))) =
      leafCenter P x z := by
    unfold leafCenter
    rw [pack_forward,(center_and_chart_conjugate R P).1,←center_eq]
  exact hOuter.trans (Prod.ext (routed_eq R P x z).symm (Prod.ext hCenter rfl))

/-- On the true ancestral tape this is the exact raw center and W/G
of the chronological address; no distributional substitution. -/
theorem at_address {F : Frame p q L E} {i j : Clock p} {l : List (Clock p)}
    {R : Radii l.length} {P : Program E l.length}
    (r : ℝ) (hr : 0<r) (a b : ℝ) (f : E×(E×E)→E×E)
    (g₁ g₂ : ℝ) (z : Input p (depth+1) d)
    (hParent : leafCenter P z.1.1 (unpack (rawTrace g₁ g₂ i z l))=rawCenter F g₁ g₂ i l z) :
    nativeRead (.append R r hr) (.block P a b f)
      (z.1.1,unpack (rawTrace g₁ g₂ i z (j::l))) =
      (nativeRead R P (z.1.1,unpack (rawTrace g₁ g₂ i z l)),
        (rawCenter F g₁ g₂ i l z,
         r • (comparisonW (nodePath i l) z,comparisonG g₁ g₂ (nodePath i l) z))) := by
  change nativeRead (.append R r hr) (.block P a b f)
      (z.1.1,(unpack (rawTrace g₁ g₂ i z l),
        (comparisonW (nodePath i l) z,comparisonG g₁ g₂ (nodePath i l) z))) = _
  rw [append_eq,hParent]

/-- Concrete comparison-table read deck on the fixed original input tape. -/
def physicalReads (F : Frame p q L E) (i : Clock p) (g₁ g₂ : ℝ)
    (z : Input p (depth+1) d) : (l : List (Clock p))→Reads E l.length
  | [] => (z.1.1,comparisonZ g₁ g₂ z)
  | _::l => (physicalReads F i g₁ g₂ z l,
      (rawCenter F g₁ g₂ i l z,radius q i l •
        (comparisonW (nodePath i l) z,comparisonG g₁ g₂ (nodePath i l) z)))

/-- No extra parent matching hypothesis: obtain every center, radius and
raw pair from the original literal chronology itself. -/
theorem from_chronology {F : Frame p q L E} {i : Clock p} {l : List (Clock p)}
    {R : Radii l.length} {P : Program E l.length}
    (hP : LiteralChronology (depth:=depth) F i l R P)
    (g₁ g₂ : ℝ) (z : Input p (depth+1) d) :
    nativeRead R P (z.1.1,unpack (rawTrace g₁ g₂ i z l))=physicalReads F i g₁ g₂ z l := by
  induction hP with
  | nil f => exact (routed_eq _ _ _ _)
  | @append l R P j hP r hr a b f hr₀ ha hb hParent ih =>
    simpa only [physicalReads,←hr₀,←ih] using
      (at_address (F:=F) (i:=i) (j:=j) r hr a b f g₁ g₂ z (hParent g₁ g₂ z))

end
end ColdStartV13.VisitStackNativeReadAddress
#print axioms ColdStartV13.VisitStackNativeReadAddress.routed_eq
#print axioms ColdStartV13.VisitStackNativeReadAddress.append_eq
#print axioms ColdStartV13.VisitStackNativeReadAddress.at_address
#print axioms ColdStartV13.VisitStackNativeReadAddress.from_chronology
