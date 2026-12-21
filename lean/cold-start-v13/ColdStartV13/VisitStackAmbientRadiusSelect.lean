import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitStackActualRelativeLog
import ColdStartV13.VisitComplementDensity
import ColdStartV13.VisitFreshJointScore
import ColdStartV13.VisitStackParallelAtoms
import ColdStartV13.VisitTraceExtension
import ColdStartV13.VisitStackObservedLagSum
import ColdStartV13.VisitStackTapeLagRouting

namespace ColdStartV13.VisitStackAmbientRadiusSelect
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaledObservedRead ColdStartV13.VisitStackScaledReadIdentity
open ColdStartV13.VisitNativeChronologicalBridge ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.VisitStackObservedLagSum ColdStartV13.VisitStackTapeLagRouting
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "A" => Array X n

private theorem selected_read (r : Slots m n) (a : Y) (i : Idx n) :
    VisitStackArrayRows.read i (selectArray r a)=readBlock (label r i) a := by
  change VisitStackArrayRows.read i ((splitCLM n (r.pack (0,a))).2)=_
  rw [split_second,read_pack]
  rfl

/-- The full physical diagonal and the chronological radius map
commute pointwise on the real selected ports. The spare and unused
rows are scaled by one, not by the smallest physical radius. -/
theorem selected_scale (r : Slots m n) (hR : r.rows.Nodup) (R : Radii n)
    (x : X) (a : Y) :
    let L := scale (assignedRadius r R) (fun i=>(assignedRadius_pos r R i).ne')
    selectPair r (x,L a)=scalePair R (selectPair r (x,a)) := by
  intro L
  rw [select_pair,select_pair]
  change (x,selectArray r (L a))=(x,forward R (selectArray r a))
  refine Prod.ext rfl ?_
  apply VisitStackFlatRows.rows_ext
  intro i
  rw [selected_read,read_forward,selected_read]
  change readBlock (label r i) (scale (assignedRadius r R) _ a)=
    relativeRadius R i • readBlock (label r i) a
  rw [scaled_read,assignedRadius_at r hR R i]

/-- Literal paid read on the full observed Hilbert tangent. This
identity is what removes any operator norm of the inverse radius
from the final stack estimate. -/
theorem actual_read (r : Slots m n) (hR : r.rows.Nodup) (R : Radii n) (P : Program X n)
    (x : X) (v : Y) :
    let L := scale (assignedRadius r R) (fun i=>(assignedRadius_pos r R i).ne')
    scaleReads R (VisitStackTapeLagRouting.read P (r.pack (x,L.symm v))) =
      outRead (scaled R P) (selectPair r (x,v)) := by
  intro L
  let w := selectPair r (x,L.symm v)
  have H := selected_scale r hR R x (L.symm v)
  change selectPair r (x,L (L.symm v))=scalePair R w at H
  rw [L.apply_symm_apply] at H
  rw [H]
  let T₀ := tapeIso (E:=X) n
  have hp : r.pack (x,L.symm v)=T₀ w := (T₀.apply_symm_apply _).symm
  rw [hp]
  change scaleReads R (outRead P (T₀.symm (T₀ w)))=
    outRead (scaled R P) (w.1,forward R w.2)
  rw [T₀.symm_apply_apply]
  exact (actual_out_scaled R P w.1 w.2).symm
end
end ColdStartV13.VisitStackAmbientRadiusSelect
#print axioms ColdStartV13.VisitStackAmbientRadiusSelect.selected_scale
#print axioms ColdStartV13.VisitStackAmbientRadiusSelect.actual_read
