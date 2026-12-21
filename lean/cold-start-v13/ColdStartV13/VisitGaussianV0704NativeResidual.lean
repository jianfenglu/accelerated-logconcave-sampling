import ColdStartV13.VisitGaussianV0704Step17FixedTrace
import ColdStartV13.VisitGaussianOffTreeEndG

namespace ColdStartV13.VisitGaussianV0704Step36IndexedClockPrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeEndG ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step17FixedTrace
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

open Classical in
/-- Exactly the signed term of the native coupled return. Physical
calls pay no clock-residual correction; terminal calls have no
clock. At a positive-rank auxiliary visit the proof of its validity
and original geometry is extracted from that actual paired call. -/
def residual (C : Data d) (B : ClockBank d) (n : Noise C.p d) : Entry C→E
  | ⟨0,_,_⟩ => 0
  | ⟨k+1,_,v⟩ =>
    if v.cmp.cfg.task=.auxiliary then
      let s:=v.cmp
      let x:=center s
      let a:=step C B n k s
      let z:=(a.W,a.G)
      let δ:=s.cfg.row.speed
      let R:=radiusRatio C s
      let hv:=valid C v.hCmp
      δ⁻¹ • ((B s.cfg.row.radius R δ x 1 z).2-fitG C hv x z)
    else 0

end
end ColdStartV13.VisitGaussianV0704Step36IndexedClockPrice
#print axioms ColdStartV13.VisitGaussianV0704Step36IndexedClockPrice.residual
