import ColdStartV13.VisitStackAuxiliaryCoefficientCenter
import ColdStartV13.VisitStackAuxiliaryTreeRestriction

namespace ColdStartV13.VisitStackAuxiliaryCoefficientKeepCenter
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitStackAuxiliaryCoefficientCenter
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select tag)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace (Total p (h+1)+1) d

/-- Every original compact native row, including its actual entering
center and both W,G coordinates, is the same deterministic read of
the complete coefficient array. No restriction on either reduction or
spare is needed for this row identity. -/
theorem actual (F : Frame p q L X) (g₁ g₂ : ℝ) (x : X) (y : A) (w : N p h) :
    let b := pack p h d (x,keep (select (p:=p) (h:=h)) y)
    let z := draw g₁ g₂ b
    (centerRay F g₁ g₂ w.val z,actualW w.val z,actualG g₁ g₂ w.val z)=
    (VisitCoefficientFreshPhysicalCenter.center F x w.val.2.1 (rayPath w.val) y,
     readBlock (noise (port w)).castSucc y,readBlock (active (port w)).castSucc y) := by
  intro b z
  have hZ : b.1.2=readBlock 0 y :=
    VisitStackAuxiliaryTreeRestriction.read_keep_root (p:=p) (h:=h) y
  have hR (v : N p h) : b.2 v=(readBlock (noise (port v)).castSucc y,
                                  readBlock (active (port v)).castSucc y) := by
    apply Prod.ext
    · exact VisitStackAuxiliaryTreeRestriction.read_keep_W v y
    · exact VisitStackAuxiliaryTreeRestriction.read_keep_G v y
  have hL : (rayPath w.val).length≤h := by
    have hv := w.property.1
    simpa only [rayPath,List.length_ofFn] using hv.le
  have hW : (actualW w.val z,actualG g₁ g₂ w.val z)=b.2 w :=
    congrArg (fun a : B p h d=>a.2 w) (realized g₁ g₂ b)
  exact Prod.ext (center F b g₁ g₂ y hZ hR w.val.2.1 w.property.2 _ hL)
    (hW.trans (hR w))

end
end ColdStartV13.VisitStackAuxiliaryCoefficientKeepCenter
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientKeepCenter.actual
