import ColdStartV13.VisitStackAuxiliaryRawTailRouting
import ColdStartV13.VisitActualTraceSlots
import ColdStartV13.VisitStackMarkArrayOnly

namespace ColdStartV13.VisitStackAuxiliaryChronologicalTail
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitStackMarkArrayOnly ColdStartV13.VisitStackBookLagStep
open ColdStartV13.VisitStackAuxiliaryRawTailRouting
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open scoped RealInnerProductSpace
noncomputable section
variable {d p : ℕ}
local notation "X" => Space d

/-- Actual last W and G tagged ports in the manuscript's chronological
padded trace. The physical position and earlier row directions vanish
in this tail restriction, including the unselected spare component. -/
theorem actual (depth nw : ℕ) (i k : Clock p) (l : List (Clock p)) (hn : l.length+1≤nw)
    (Z : ArraySpace (dim p depth nw) d) :
    let S := slots depth nw i (k::l) hn
    let W := aux (p:=p) depth nw l.length (by omega)
    let G := phys depth nw (Frame.nodePath i l)
    rawTail ((arrayCovector Z).comp (S.fill (d:=d)))=(innerSL ℝ Z).comp (pairPort W G) := by
  intro S W G
  have hp (v : ArraySpace (dim p depth nw) d) :
      arrayCovector Z (0,v)=inner ℝ Z v := by
    change ((toDual ℝ (ArraySpace (dim p depth nw) d)) Z) v=inner ℝ Z v
    simp only [toDual_apply_apply]
  have h := raw_tail (slots depth nw i l (by omega)) W G (arrayCovector Z) Z hp
  exact h
end
end ColdStartV13.VisitStackAuxiliaryChronologicalTail
#print axioms ColdStartV13.VisitStackAuxiliaryChronologicalTail.actual
