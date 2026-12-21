import ColdStartV13.VisitGaussianNativeParentLayout
import ColdStartV13.VisitGaussianNativeParentLocality

namespace ColdStartV13.VisitGaussianV0704Step30ParentReplay
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeRequestLayout ColdStartV13.VisitGaussianOffTreeCompareSupport
open ColdStartV13.VisitGaussianV0704Step29AncestorRequests ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitNoisePathTrace
noncomputable section
variable {d : ℕ}

/-- The original deterministic numerical parent does not see any
requests of its untouched output children. Transfer the already-paid
addresses from the original fixed layout into the actual state. -/
theorem same_step (C : Data d) (B : ClockBank d) (n n' : Noise C.p d)
    (k : ℕ) (s : State C.p d) {cfg : Config C.p d} (L : layout s.cfg=layout cfg)
    (hCache : ∀ p,n p .physical=n' p .physical)
    (H : ∀ a∈paidHere C k cfg,n a.1 a.2=n' a.1 a.2) :
    step C B n k s=step C B n' k s := by
  apply same_step_here C B n n' k s hCache
  intro a ha
  apply H a
  rw [←layout_paid C k L]
  exact ha

/-- The child row and stored solve are reproducible with no private
output coordinates exposed, including its actual numerical force table. -/
theorem same_output (C : Data d) (B : ClockBank d) (n n' : Noise C.p d)
    (k : ℕ) (s : State C.p d) {cfg : Config C.p d} (L : layout s.cfg=layout cfg)
    (hCache : ∀ p,n p .physical=n' p .physical)
    (H : ∀ a∈paidHere C k cfg,n a.1 a.2=n' a.1 a.2)
    (hv : ColdStartV13.VisitGaussianOffTreeSolve.Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed)
    (i : ColdStartV13.VisitGrid.Clock C.p) :
    advance C s hv (step C B n k s) i=advance C s hv (step C B n' k s) i := by
  exact congrArg (fun w=>advance C s hv w i) (same_step C B n n' k s L hCache H)

end
end ColdStartV13.VisitGaussianV0704Step30ParentReplay
#print axioms ColdStartV13.VisitGaussianV0704Step30ParentReplay.same_step
