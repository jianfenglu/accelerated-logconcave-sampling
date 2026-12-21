import ColdStartV13.VisitImpulseNativeCompactDefectSlot
import ColdStartV13.VisitImpulseNativeTrueAvRead
import ColdStartV13.VisitImpulseCompactObservedRaw

namespace ColdStartV13.VisitImpulseNativeStaticClockAddress
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientChartAddresses
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitImpulseNativeCompactDefectRead ColdStartV13.VisitImpulseNativeCompactDefectSlot
open ColdStartV13.VisitImpulseCompactObservedRaw ColdStartV13.VisitImpulsePhysicalFibreDefect
open ColdStartV13.VisitImpulseNativeTrueAvRead ColdStartV13.VisitImpulseFullArrayPair
noncomputable section
variable {d p h H : ℕ} {q L : ℝ}
local notation "X" => Space d

theorem fixed (F : Frame p q L X) (hh : h+1=H) (x : X) (t : ℝ) (w : N p h)
    (j : Fin (ClockScheduledRetainedColumn.size p H)) (y : ArraySpace (Total p H+1) d)
    (hW : (reads p H d).W (key w)=readBlock (noise j))
    (hG : (reads p H d).G (key w)=readBlock (active j)) :
    let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
    paddedDefect F x t w (castArray (congrArg (fun k=>Total p k+1) hh.symm) y) =
      defect F hr.1 hr.2 t (center F x w.val.2.1 (rayPath w.val) y,
        (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)) := by
  subst H
  exact VisitImpulseNativeCompactDefectSlot.slot F x t w j y hW hG

/-- A native selected clock and its compact original tree node carry
literally the same signed log defect, not merely the same derivative
bound. The dependent address is fixed by its original path. -/
theorem actual (C : Data d) (hH : h+1=C.H) (i : Root C.p) (a : Prefix C.p C.H)
    (t : ℝ) (x : X) (y : ArraySpace (Total C.p C.H+1) d) :
    let w : N C.p h :=
      ⟨⟨⟨a.1.val,by have := a.1.isLt; omega⟩,i.val,a.2⟩,
        by change a.1.val<h; have := a.1.isLt; omega,i.property⟩
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    paddedDefect C.frame x t w (castArray (congrArg (fun k=>Total C.p k+1) hH.symm) y) =
      defect C.frame hr.1 hr.2 t (physicalRead C i a (x,y)) := by
  intro w hr
  let j := nodeSlot C i a
  have hW : (reads C.p C.H d).W (key w)=readBlock (noise j) :=
    (synchronized (d:=d) i a).choose_spec.2.1
  have hG : (reads C.p C.H d).G (key w)=readBlock (active j) :=
    (synchronized (d:=d) i a).choose_spec.2.2
  exact fixed C.frame hH x t w j y hW hG

end
end ColdStartV13.VisitImpulseNativeStaticClockAddress
#print axioms ColdStartV13.VisitImpulseNativeStaticClockAddress.actual
