import ColdStartV13.VisitGaussianV0704Step17FixedTrace

namespace ColdStartV13.VisitGaussianV0704Step38FixedChildIndex
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianV0704Step17FixedTrace
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

/-- Only legal native outputs, in the exact clock list retained by
the route. A terminal has none; auxiliary references are not outputs. -/
def outputs (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d) :
    Entry C→List (Entry C)
  | ⟨0,_,_⟩ => []
  | ⟨k+1,b,s⟩ => (outputClocks C.p s.exec.task).map
    (fun j=>⟨k,b+1,VisitGaussianV0704Step16PairedTree.output C B g n s j⟩)

theorem trace_root (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (n : Noise C.p d) (k b : ℕ) (s : Paired C b k) :
    (⟨k,b,s⟩ : Entry C) ∈ trace C B g n k b s := by
  cases k with
  | zero => rw [trace]; exact List.mem_cons_self
  | succ k => rw [trace,List.cons_append]; exact List.mem_cons_self

set_option maxHeartbeats 75000 in
/-- Native output membership for a head at an actual positive rank;
only the same native output index and its actual entry are used. -/
theorem output_mem_when_root (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (n : Noise C.p d) (k b : ℕ) (s : Paired C b (k+1)) (q : Entry C)
    (hq : q∈outputs C B g n ⟨k+1,b,s⟩) : q∈trace C B g n (k+1) b s := by
  change q ∈ (outputClocks C.p s.exec.task).map
    (fun i=>⟨k,b+1,VisitGaussianV0704Step16PairedTree.output C B g n s i⟩) at hq
  obtain ⟨i,hi,he⟩:=List.mem_map.mp hq
  rw [←he,trace,List.cons_append]
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i,hi,trace_root C B g n k (b+1)
    (VisitGaussianV0704Step16PairedTree.output C B g n s i)⟩

end
end ColdStartV13.VisitGaussianV0704Step38FixedChildIndex
#print axioms ColdStartV13.VisitGaussianV0704Step38FixedChildIndex.trace_root
#print axioms ColdStartV13.VisitGaussianV0704Step38FixedChildIndex.output_mem_when_root
