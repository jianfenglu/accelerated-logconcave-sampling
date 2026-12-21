import ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex

open private ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path
  from ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
namespace ColdStartV13.VisitGaussianV0704Step38FixedChildIndex
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeLayout (Layout)
open ColdStartV13.VisitGaussianV0704Step17FixedTrace ColdStartV13.VisitGaussianV0704Step20WeightedIndex
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

/-- Use the fixed layout label list, not a transport through the
length of the realized physical forest. Its unique original path
then identifies the real numerical entry. -/
theorem index_of_mem (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) {u : Entry C} (hu : u∈forest C B g n X Z) :
    ∃ j : I C B,entryAt C B g n X Z j=u := by
  have hU : label u∈(forest C B g n X Z).map label := List.mem_map.mpr ⟨u,hu,rfl⟩
  have hLayout : (forest C B g n X Z).map label=(nominal C B).map label :=
    forest_layout C B g (fun _=>0) n (fun _ _=>0) X Z 0 0
  rw [hLayout] at hU
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hU
  have hi' : i<(nominal C B).length := by simpa only [List.length_map] using hi
  let j : I C B := ⟨i,hi'⟩
  have hLabel : label ((nominal C B).get j)=label u := by
    simpa only [j,List.get_eq_getElem,List.getElem_map] using he
  have hPath : (label (entryAt C B g n X Z j)).path=(label u).path :=
    congrArg Layout.path ((at_label C B g n X Z j).trans hLabel)
  exact ⟨j,ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path
    C B g n X Z (List.get_mem _ _) hu hPath⟩

end
end ColdStartV13.VisitGaussianV0704Step38FixedChildIndex
#print axioms ColdStartV13.VisitGaussianV0704Step38FixedChildIndex.index_of_mem
