import ColdStartV13.VisitImpulseCompactClockReads
import ColdStartV13.VisitImpulsePhysicalTreeEntropyPlan

namespace ColdStartV13.VisitImpulseNativeCompactDefectRead
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitImpulseCompactClockReads
open ColdStartV13.VisitImpulsePhysicalFibreDefect
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientEarlierCenters
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Node" => N p h
local notation "Y" => ArraySpace (Total p (h+1)+1) d
local notation "T" => State d (M p h)

/-- Literal compact static local defect later evaluated at unit clock.
The centre is the real ancestor-only preimage, not an independently
rendered chart. -/
def rawDefect (F : Frame p q L X) (g₁ g₂ t : ℝ) (w : Node) (z : T) : ℝ :=
  let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
  let v := draw g₁ g₂ (pack p h d z)
  defect F hr.1 hr.2 t (centerRay F g₁ g₂ w.val v,(pack p h d z).2 w)

def paddedDefect (F : Frame p q L X) (x : X) (t : ℝ) (w : Node) (y : Y) : ℝ :=
  let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
  let k := tag w
  defect F hr.1 hr.2 t (center F x w.val.2.1 (rayPath w.val) y,
    (readBlock (noise k).castSucc y,readBlock (active k).castSucc y))

/-- The exact original entropy test itself, not just the transformed
coordinate, agrees under the certified finite raw tape restriction. -/
theorem pointwise (F : Frame p q L X) (g₁ g₂ : ℝ) (x : X) (t : ℝ) (w : Node) (y : Y) :
    rawDefect F g₁ g₂ t w (compactState x y)=paddedDefect F x t w y := by
  have hC := centre_read F g₁ g₂ x y w
  have hP := congrArg (fun z : B p h d=>z.2 w) (realized g₁ g₂ (pack p h d (compactState x y)))
  have hP' :
      (actualW w.val (compactDraw g₁ g₂ x y),actualG g₁ g₂ w.val (compactDraw g₁ g₂ x y)) =
        (readBlock (noise (tag w)).castSucc y,readBlock (active (tag w)).castSucc y) :=
    Prod.ext (pair_read g₁ g₂ x y w).1 (pair_read g₁ g₂ x y w).2
  change (actualW w.val (compactDraw g₁ g₂ x y),actualG g₁ g₂ w.val (compactDraw g₁ g₂ x y)) =
    (pack p h d (compactState x y)).2 w at hP
  unfold rawDefect paddedDefect
  change defect _ _ _ _ (centerRay F g₁ g₂ w.val (compactDraw g₁ g₂ x y),
    (pack p h d (compactState x y)).2 w)=_
  rw [hC,←hP,hP']

end
end ColdStartV13.VisitImpulseNativeCompactDefectRead
#print axioms ColdStartV13.VisitImpulseNativeCompactDefectRead.pointwise
