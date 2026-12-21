import ColdStartV13.VisitGaussianV0704NativeSubtrace

namespace ColdStartV13.VisitGaussianV0704NativeOutputContained
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianV0704Step16PairedTree ColdStartV13.VisitGaussianV0704Step17FixedTrace
open ColdStartV13.VisitGaussianV0704Step38FixedChildIndex ColdStartV13.VisitGaussianV0704NativeSubtrace
noncomputable section
variable {d : ℕ}

theorem all (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (v q : Entry C) (h : q∈outputs C B g n v) :
    q∈subtrace C B g n v := by
  rcases v with ⟨k,b,s⟩
  cases k with
  | zero =>
    change q∈([] : List (Entry C)) at h
    exact (List.not_mem_nil h).elim
  | succ k =>
    change q∈trace C B g n (k+1) b s
    exact output_mem_when_root C B g n k b s q h

end
end ColdStartV13.VisitGaussianV0704NativeOutputContained
#print axioms ColdStartV13.VisitGaussianV0704NativeOutputContained.all
