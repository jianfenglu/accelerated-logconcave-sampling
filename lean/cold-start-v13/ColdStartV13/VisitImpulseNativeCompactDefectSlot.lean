import ColdStartV13.VisitImpulseNativeCompactDefectRead

namespace ColdStartV13.VisitImpulseNativeCompactDefectSlot
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGrid ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitImpulseCompactClockReads
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.VisitImpulseNativeCompactDefectRead
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d

/-- Equality of original clock tests via the actual read of the
original labelled fields. No uniqueness of an arbitrary dependent
index witness is needed. -/
theorem slot (F : Frame p q L X) (x : X) (t : ℝ) (w : N p h)
    (j : Fin (ClockScheduledRetainedColumn.size p (h+1))) (y : Y)
    (hW : (reads p (h+1) d).W (key w)=readBlock (noise j))
    (hG : (reads p (h+1) d).G (key w)=readBlock (active j)) :
    let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
    paddedDefect F x t w y =
      defect F hr.1 hr.2 t
        (center F x w.val.2.1 (rayPath w.val) y,
         (readBlock (noise j).castSucc y, readBlock (active j).castSucc y)) := by
  intro hr
  obtain ⟨hw,hg⟩ := label_read w y
  have hWr : (reads p (h+1) d).W (key w) (VisitCoefficientSplitArray.keep y)=
      readBlock (noise j).castSucc y := by
    rw [hW]
    exact keep_block _ _
  have hGr : (reads p (h+1) d).G (key w) (VisitCoefficientSplitArray.keep y)=
      readBlock (active j).castSucc y := by
    rw [hG]
    exact keep_block _ _
  have h₁ : readBlock (noise (tag w)).castSucc y=readBlock (noise j).castSucc y :=
    hw.symm.trans hWr
  have h₂ : readBlock (active (tag w)).castSucc y=readBlock (active j).castSucc y :=
    hg.symm.trans hGr
  dsimp only [paddedDefect]
  rw [h₁,h₂]

end
end ColdStartV13.VisitImpulseNativeCompactDefectSlot
#print axioms ColdStartV13.VisitImpulseNativeCompactDefectSlot.slot
