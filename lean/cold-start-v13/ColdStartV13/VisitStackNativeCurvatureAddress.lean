import ColdStartV13.VisitStackNativeReadAddress
import ColdStartV13.VisitStackDiscreteCurvatureUnique

namespace ColdStartV13.VisitStackNativeCurvatureAddress
open MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitAncestralStack ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackPureInitialRowPrice ColdStartV13.VisitStackPureLocalRowPrice
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackDiscreteCurvatureUnique
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackNativeReadAddress
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
open ColdStartV13.VisitFreshLocalRows
noncomputable section
variable {d p depth : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)

/-- The discrete reference price with one arbitrary unused last-read
clock, on the exact original sequential read deck. -/
def gram (F : Frame p q L E) (μ : Measure E) (u : Times) :
    {n : ℕ}→(R : Radii n)→unitRadii R→Reads E n→E→ℝ
  | _, .root, _, y,v => initialGram F μ y v v
  | _, .append R _r hr, h,y,v => gram F μ u R h.1 y.1 v + localGram F hr h.2 μ u y.2 v v

theorem isGram (F : Frame p q L E) (μ : Measure E) (u : Times)
    {n : ℕ} (R : Radii n) (hR : unitRadii R) : DiscreteH F μ R (gram F μ u R hR) := by
  induction R with
  | root => exact .root
  | append R r hr ih => exact .append (ih hR.1) r hr hR.2 u

/-- Explicit original root/cube price before any projection, on the
true initial Z and all native ancestor pairs and their physical centers. -/
def rawEnergy (F : Frame p q L E) (μ : Measure E) (i : Clock p) (u : Times)
    (g₁ g₂ : ℝ) (z : Input p (depth+1) d) (v : E) : List (Clock p)→ℝ
  | [] => initialGram F μ (z.1.1,comparisonZ g₁ g₂ z) v v
  | _::l =>
      let r := radius q i l
      let hr := radius_bounds F.q_pos F.q_ceil i l
      rawEnergy F μ i u g₁ g₂ z v l + localGram F hr.1 hr.2 μ u
        (rawCenter F g₁ g₂ i l z,
         r • (comparisonW (nodePath i l) z,comparisonG g₁ g₂ (nodePath i l) z)) v v

theorem at_physicalReads {F : Frame p q L E} {i : Clock p} {l : List (Clock p)}
    {R : Radii l.length} {P : Program E l.length}
    (hP : LiteralChronology (depth:=depth) F i l R P)
    (hR : unitRadii R) (μ : Measure E) (u : Times) (g₁ g₂ : ℝ)
    (z : Input p (depth+1) d) (v : E) :
    gram F μ u R hR (physicalReads F i g₁ g₂ z l) v = rawEnergy F μ i u g₁ g₂ z v l := by
  induction hP with
  | nil f => rfl
  | @append l R P j hP r hr a b f hr₀ ha hb hParent ih =>
    subst r
    simp only [gram,physicalReads,rawEnergy, ih hR.1]

/-- Any certified discrete Hessian of the original chart evaluates to
these exact physical rows; no completed/boundary Hessian is substituted. -/
theorem actual {F : Frame p q L E} {i : Clock p} {l : List (Clock p)}
    {R : Radii l.length} {P : Program E l.length} (hR : unitRadii R)
    (hP : LiteralChronology (depth:=depth) F i l R P)
    (μ : Measure E) (u : Times) (g₁ g₂ : ℝ) (z : Input p (depth+1) d) (v : E)
    {H : Reads E l.length→E→ℝ} (hD : DiscreteH F μ R H) :
    H (nativeRead R P (z.1.1,unpack (rawTrace g₁ g₂ i z l))) v =
      rawEnergy F μ i u g₁ g₂ z v l := by
  rw [discreteH_unique F μ hD (isGram F μ u R hR),from_chronology hP]
  exact at_physicalReads hP hR μ u g₁ g₂ z v

end
end ColdStartV13.VisitStackNativeCurvatureAddress
#print axioms ColdStartV13.VisitStackNativeCurvatureAddress.isGram
#print axioms ColdStartV13.VisitStackNativeCurvatureAddress.at_physicalReads
#print axioms ColdStartV13.VisitStackNativeCurvatureAddress.actual
