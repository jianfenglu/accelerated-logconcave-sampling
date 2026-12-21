import ColdStartV13.VisitEdropActualNoiseColumn
import ColdStartV13.VisitImpulseNativeExactClockInput

namespace ColdStartV13.VisitEdropActualPreNoisePoint
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitEdropActualNoiseColumn
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ComparisonTableTree
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d (M p h)

/-- The actual outgoing unrefreshed and unblurred pair read from the
literal full tree and original root/shear at the true all-ones axis. -/
def nativeRead (F : Frame p q L X) (g₁ g₂ : ℝ) (z : E) : X×X :=
  let s := sampleLength (1/16) g₁ g₂
  let J := lift (d:=d) (basis (slot (p:=p) (h:=h) none))
  let Q := lift (d:=d) (nativeAxis p h g₁ g₂)
  let v := VisitImpulseNativeExactHead.formula F J (VisitImpulseNativeExactLocal.formula F g₁ g₂ z)
  (v.1+(s/2) • Q.adjoint v.2-(1/2:ℝ) • J.adjoint v.2,Q.adjoint v.2)

end
end ColdStartV13.VisitEdropActualPreNoisePoint
