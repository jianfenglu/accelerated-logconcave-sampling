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

/-- The two current native ports belong to the old cache or to the
actual paid packet, never to an unvisited output descendant. -/
theorem ports (C : Data d) (n n' : Noise C.p d) (k : ℕ) (s : State C.p d)
    (hCache : ∀ p,n p .physical=n' p .physical)
    (h : ∀ a∈paidHere C k s.cfg,n a.1 a.2=n' a.1 a.2) :
    n s.cfg.path .shift=n' s.cfg.path .shift ∧ readGain n s.cfg=readGain n' s.cfg := by
  have hN : n s.cfg.path .shift=n' s.cfg.path .shift := h _
    (current_mem (C:=C) (k:=k) (cfg:=s.cfg) .shift (by unfold requestRoles;split <;> simp))
  have hG : readGain n s.cfg=readGain n' s.cfg := by
    by_cases hp : s.cfg.task=.physical
    · simpa only [readGain,hp,ite_true] using hCache s.cfg.path
    by_cases hd : s.cfg.task=.decode
    · simpa [readGain,hd] using hCache s.cfg.path
    have ha : s.cfg.task=.auxiliary := by
      cases ht : s.cfg.task with
      | physical => exact (hp ht).elim
      | auxiliary => rfl
      | decode => exact (hd ht).elim
    have hA := h (s.cfg.path,.auxiliary) (current_mem (C:=C) (k:=k) (cfg:=s.cfg) .auxiliary (by simp [requestRoles,ha]))
    simpa only [readGain,hp,hd,ite_false] using hA
  exact ⟨hN,hG⟩

end
end ColdStartV13.VisitGaussianV0704Step30ParentReplay
#print axioms ColdStartV13.VisitGaussianV0704Step30ParentReplay.ports
