import ColdStartV13.VisitGaussianV0704Step20WeightedIndex
import ColdStartV13.VisitGaussianV0704NativeOutputContained

namespace ColdStartV13.VisitGaussianV0704Step38FixedChildIndex
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianV0704Step16PairedTree ColdStartV13.VisitGaussianV0704Step17FixedTrace
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex ColdStartV13.VisitGaussianV0704NativeSubtrace
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

theorem forest_closed (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (v q : Entry C) (hv : v∈forest C B g n X Z) (hq : q∈outputs C B g n v) :
    q∈forest C B g n X Z := by
  obtain ⟨i,hi,hv'⟩:=List.mem_flatMap.mp hv
  have hp := VisitGaussianV0704NativeOutputContained.all C B g n v q hq
  have hm := contained C B g n _ _ _ v hv' q hp
  exact List.mem_flatMap.mpr ⟨i,hi,hm⟩

end
end ColdStartV13.VisitGaussianV0704Step38FixedChildIndex
#print axioms ColdStartV13.VisitGaussianV0704Step38FixedChildIndex.forest_closed
