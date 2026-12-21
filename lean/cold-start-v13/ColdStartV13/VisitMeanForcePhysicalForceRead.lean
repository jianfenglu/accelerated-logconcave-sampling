import ColdStartV13.VisitMeanForcePositiveCarrier
import ColdStartV13.VisitMeanForceAncestralRead

/-! The physical conditional force observable itself, free of a
chosen program in its definition. The existing exact original
program is a pointwise realization on the same raw tape. -/
namespace ColdStartV13.VisitMeanForcePhysicalForceRead
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.ClockScheduledTableAddresses (Root)
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitMeanForceLeafDirection
open ColdStartV13.VisitMeanForceTraceRestriction ColdStartV13.VisitImpulseCompactClockReads
open ColdStartV13.VisitMeanForcePositiveCarrier
noncomputable section
variable {p H d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p H+1) d

def force (F : Frame p q L X) (i : Root p) (l : List (Clock p))
    (Q : X→X) (ξ : ℝ) (x : X) (y : Y) : X :=
  ξ • center F x i.val l y+ Q (center F x i.val l y)

theorem actual (hH : 0<H) (F : Frame p q L X) (i : Root p) (l : List (Clock p))
    (hl : l.length≤H-1) (P : Program X l.length)
    (hP : ∀ (g₁ g₂ : ℝ) (z : Input p ((H-1)+1) d),
      leafCenter P z.1.1 (unpack (rawTrace (depth:=H-1) g₁ g₂ i.val z l))
        = rawCenter F g₁ g₂ i.val l z)
    (Q : X→X) (ξ : ℝ) (x : X) :
    paddedReadPositive hH i l hl P Q ξ x = force (H:=H) F i l Q ξ x := by
  cases H with
  | zero => omega
  | succ h =>
    have hl' : l.length≤h := by simpa using hl
    funext y
    have hLeaf : leafCenter P x (traceLift i l hl' y) =
        center F x i.val l y := by
      rw [true_read i l hl' 1 1 x y]
      have hc := hP 1 1 (compactDraw 1 1 x y)
      change leafCenter P x (unpack (rawTrace 1 1 i.val (compactDraw 1 1 x y) l)) =
        rawCenter F 1 1 i.val l (compactDraw 1 1 x y) at hc
      exact hc.trans (physical_center F 1 1 x y i l hl').symm
    change ξ • leafCenter P x (traceLift i l hl' y) + Q (leafCenter P x (traceLift i l hl' y)) =
      ξ • center F x i.val l y + Q (center F x i.val l y)
    rw [hLeaf]

end
end ColdStartV13.VisitMeanForcePhysicalForceRead
#print axioms ColdStartV13.VisitMeanForcePhysicalForceRead.actual
