import ColdStartV13.VisitGaussianV0704Step29AncestorRequests
import ColdStartV13.VisitGaussianNativeComparisonStep

namespace ColdStartV13.VisitGaussianV0704Step30ParentReplay
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeRequestLayout ColdStartV13.VisitGaussianOffTreeCompareSupport
open ColdStartV13.VisitGaussianV0704Step29AncestorRequests ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitNoisePathTrace
noncomputable section
variable {d : ℕ}

attribute [local irreducible] VisitGaussianOffTreeCompareVisit.visit

/-- Each saved reference return reads its own original finite request
packet, already paid by the current parent. -/
theorem same_ref_return (C : Data d) (B : ClockBank d) (n n' : Noise C.p d) (k : ℕ) (s : State C.p d)
    (hCache : ∀ p,n p .physical=n' p .physical)
    (h : ∀ i∈paidHere C k s.cfg,n i.1 i.2=n' i.1 i.2)
    (a : Addr C.p×ℝ) (ha : a∈activeRefs s.cfg.row) :
    (reference s a.1).map (visit C B n k)=(reference s a.1).map (visit C B n' k) := by
  simp only [VisitGaussianOffTreeCompareVisit.reference,Option.map_map]
  apply Option.map_congr
  intro cfg e
  let q : State C.p d := {s with cfg:=cfg}
  have hRaw (i : Slot C.p) (hi : i∈nativeSupport C k q.cfg) :
      n i.1 i.2=n' i.1 i.2 :=
    h i (reference_mem C k s.cfg cfg a ha e i hi)
  change visit C B n k q=visit C B n' k q
  exact VisitGaussianOffTreeCompareSupport.congr C B n n' hCache k q hRaw

end
end ColdStartV13.VisitGaussianV0704Step30ParentReplay
#print axioms ColdStartV13.VisitGaussianV0704Step30ParentReplay.same_ref_return
