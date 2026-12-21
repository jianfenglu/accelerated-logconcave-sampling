import ColdStartV13.VisitMeanForceAncestralTag

/-! The price and the physical leaf read share the same constructed
ancestral program.  The first local pair input is the raw W and the
second input its native G, in chronological order, with no new chart. -/
namespace ColdStartV13.VisitMeanForceAncestralRead
open Set MeasureTheory
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid ColdStartV13.Quadrature
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitMeanForceLeafDirection
open ColdStartV13.VisitActualStackFullWitness
noncomputable section
variable {d p depth:ℕ}
local notation "E" => V (Fin d)

theorem rawTrace_pack (g₁ g₂:ℝ) (i:Clock p) (z:Input p (depth+1) d)
    (l:List (Clock p)):
    pack z.1.1 (unpack (rawTrace g₁ g₂ i z l))=rawTrace g₁ g₂ i z l:=by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change (pack z.1.1 (unpack (rawTrace g₁ g₂ i z l)),
        comparisonW (nodePath i l) z,comparisonG g₁ g₂ (nodePath i l) z)=
      (rawTrace g₁ g₂ i z l,comparisonW (nodePath i l) z,comparisonG g₁ g₂ (nodePath i l) z)
    rw [ih]

theorem leaf_actual {q L:ℝ} (F:Frame p q L E) (hp:1≤p)
    (l:List (Clock p)) (hl:l.length≤depth) (P:Program E l.length)
    (i:Clock p) (g₁ g₂:ℝ) (z:Input p (depth+1) d)
    (hChart:chart P (rawTrace g₁ g₂ i z l)=obsTrace F hp g₁ g₂ i z l hl)
    (hRead:center P (obsTrace F hp g₁ g₂ i z l hl)=rawCenter F g₁ g₂ i l z):
    leafCenter P z.1.1 (unpack (rawTrace g₁ g₂ i z l))=rawCenter F g₁ g₂ i l z:=by
  let a:=unpack (rawTrace g₁ g₂ i z l)
  have hRoot:pack z.1.1 a=rawTrace g₁ g₂ i z l:=rawTrace_pack g₁ g₂ i z l
  have hObs:chart P (pack z.1.1 a)=pack z.1.1 (observedArray P (z.1.1,a)):=
    packed_chart_split P z.1.1 a
  change Center P (z.1.1,observedArray P (z.1.1,a))=_
  rw [center_eq,←hObs,hRoot,hChart]
  exact hRead

end
end ColdStartV13.VisitMeanForceAncestralRead
#print axioms ColdStartV13.VisitMeanForceAncestralRead.rawTrace_pack
#print axioms ColdStartV13.VisitMeanForceAncestralRead.leaf_actual
