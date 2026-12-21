import ColdStartV13.VisitGaussianV0704ConditionedTape

/-! Unconditioned two-table comparator read at a specified physical path. -/
namespace ColdStartV13.V0704CanonicalCenters
open ClockScheduledHstarPrice VisitGrid VisitController VisitArrayConditioning ComparisonPhysicalDraws
open VisitGaussianV0704Step09Chronology (A rootDraw)
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

def pairRead (C : Data d) (X : E) (i : Clock C.p) (l : List (Clock C.p))
    (z : A C×A C) : E :=
  C.frame.physicalCenter X (rootDraw C z.1)
    (fun v=>readBlock (pickSlot (C.k/2) v) z.2)
    (fun v=>readBlock (pickSlot (C.k/2) v) z.1) i l

end
end ColdStartV13.V0704CanonicalCenters
