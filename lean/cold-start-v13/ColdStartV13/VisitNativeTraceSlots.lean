import ColdStartV13.VisitActualPositionSourceLaw
import ColdStartV13.ComparisonPhysicalDraws
namespace ColdStartV13.VisitNativeTraceSlots
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
noncomputable section

theorem sourceFrontier_all {p : ℕ} (i : Clock p) (hi : i ∈ rootIndices p) (l : List (Clock p)) :
    ∃ w, (nodePath i l,w) ∈ sourceFrontier p l.length := by
  induction l with
  | nil =>
    exact ⟨_,List.mem_map_of_mem (f:=fun i : Clock p => ([Edge.root i.val],Quadrature.fejer (gridN p) i)) hi⟩
  | cons j l ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w*outputWeight p j,List.mem_flatMap.mpr ⟨(nodePath i l,w),hw,?_⟩⟩
    refine List.mem_map.mpr ⟨(j,outputWeight p j),?_,rfl⟩
    exact List.mem_map_of_mem (f:=fun j : Clock p => (j,outputWeight p j)) (List.mem_finRange j)

theorem physical_path_present {p depth : ℕ} (i : Clock p) (hi : i ∈ rootIndices p)
    (l : List (Clock p)) (hl : l.length < depth) :
    ∃ w, (nodePath i l,w) ∈ physicalWeights p (depth+1) := by
  obtain ⟨w,hm⟩ := sourceFrontier_all i hi l
  exact ⟨w,physicalWeights_frontiers p depth ▸ List.mem_flatten.mpr
    ⟨sourceFrontier p l.length,List.mem_map_of_mem (f:=sourceFrontier p) (List.mem_range.mpr hl),hm⟩⟩

theorem nodePath_length {p : ℕ} (i : Clock p) (l : List (Clock p)) : (nodePath i l).length = l.length+1 := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [nodePath,ih]
theorem picked_val_inj {p H : ℕ} {a b : List (Edge p)} (ha : ∃ w, (a,w) ∈ physicalWeights p H)
    (hb : ∃ w, (b,w) ∈ physicalWeights p H) (he : (pickSlot H a).val = (pickSlot H b).val) : a=b := by
  obtain ⟨ha',ha₀⟩ := pickSlot_exact ha
  obtain ⟨hb',hb₀⟩ := pickSlot_exact hb
  rw [← ha₀, ← hb₀]
  congr 2
  omega
theorem picked_val_pos {p H : ℕ} (a : List (Edge p)) : 0 < (pickSlot H a).val := by
  change 0 < _ + 1
  omega
theorem picked_val_lt {p H : ℕ} {a : List (Edge p)} (ha : ∃ w, (a,w) ∈ physicalWeights p H) :
    (pickSlot H a).val < (physicalWeights p H).length + 1 := by
  obtain ⟨h,_⟩ := pickSlot_exact ha
  have := picked_val_pos (H:=H) a
  omega
end
end ColdStartV13.VisitNativeTraceSlots
#print axioms ColdStartV13.VisitNativeTraceSlots.physical_path_present