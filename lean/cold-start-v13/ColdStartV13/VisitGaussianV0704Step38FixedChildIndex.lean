import ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
import ColdStartV13.VisitGaussianV0704NativeOutputForest
import ColdStartV13.VisitGaussianV0704NativeOutputOrdinal

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
open private ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path
  from ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
namespace ColdStartV13.VisitGaussianV0704Step38FixedChildIndex
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianV0704Step17FixedTrace ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step34CursorTrace
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

set_option maxHeartbeats 400000 in
/-- On each physical/auxiliary internal cursor the literal native
output at index i is another fixed visit index, valid on all original
realizations. No relabeling by the random table values is involved. -/
theorem fixed (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ} (V : Tracked C P t g₁ g₂ b (k+1))
    (X : E) (j : I C B) (hV : ∀w,entryAt C B g (CNoise C P t g₁ g₂ w) X
      (CRoot C P t g₁ g₂ w) j=⟨k+1,b,V.run w⟩)
    (i : Clock C.p) (hi : i∈outputClocks C.p V.cfg.task) :
    ∃ m : I C B,∀w,entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) m =
      ⟨k,b+1,VisitGaussianV0704Step16PairedTree.output C B g (CNoise C P t g₁ g₂ w) (V.run w) i⟩ := by
  let N := CNoise C P t g₁ g₂
  let Z := CRoot C P t g₁ g₂
  let Y := fun w : Realization d=>entryAt C B g (N w) X (Z w) j
  let T := fun w : Realization d=>
    (⟨k,b+1,VisitGaussianV0704Step16PairedTree.output C B g (N w) (V.run w) i⟩ : Entry C)
  have hT (w : Realization d) : T w∈outputs C B g (N w) (Y w) := by
    rw [show Y w=⟨k+1,b,V.run w⟩ from hV w]
    change T w ∈ (outputClocks C.p (V.run w).exec.task).map
      (fun j=>⟨k,b+1,VisitGaussianV0704Step16PairedTree.output C B g (N w) (V.run w) j⟩)
    have ht : (V.run w).exec.task=V.cfg.task :=
      congrArg Layout.task (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w)
    exact List.mem_map.mpr ⟨i,by rwa [ht],rfl⟩
  have hF (w : Realization d) : T w∈forest C B g (N w) X (Z w) :=
    forest_closed C B g (N w) X (Z w) (Y w) (T w) (List.get_mem _ _) (hT w)
  let w₀ : Realization d := fun _=>0
  obtain ⟨m,hm⟩:=ColdStartV13.VisitGaussianV0704Step38FixedChildIndex.index_of_mem C B g (N w₀) X (Z w₀) (hF w₀)
  obtain ⟨V',hV'⟩:=VisitGaussianV0704Step34CursorTrace.output C B bank g V i hi
  have ht (w : Realization d) : label (T w)=label (T w₀) := by
    have hl (s : Realization d) : label (T s)=layout V'.cfg := by
      change layout (VisitGaussianV0704Step16PairedTree.output C B g (N s) (V.run s) i).exec=_
      rw [←hV' s]
      exact ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V' s
    exact (hl w).trans (hl w₀).symm
  refine ⟨m,?_⟩
  intro w
  let u := entryAt C B g (N w) X (Z w) m
  have he : label u=label (T w) := by
    rw [show label u=label ((nominal C B).get m) from at_label C B g (N w) X (Z w) m,
      ←at_label C B g (N w₀) X (Z w₀) m,hm,ht w]
  exact ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path C B g (N w) X (Z w) (List.get_mem _ _) (hF w) (congrArg Layout.path he)

end
end ColdStartV13.VisitGaussianV0704Step38FixedChildIndex
#print axioms ColdStartV13.VisitGaussianV0704Step38FixedChildIndex.fixed
