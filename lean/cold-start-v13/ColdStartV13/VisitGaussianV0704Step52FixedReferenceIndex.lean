import ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
import ColdStartV13.VisitGaussianV0704NativeSubtrace
import ColdStartV13.VisitGaussianV0704NativeOutputOrdinal

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
open private ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path
  from ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
namespace ColdStartV13.VisitGaussianV0704Step52FixedReferenceIndex
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianV0704Step17FixedTrace ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step34CursorTrace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- Unlike output copies, a reference is addressed by the caller's
saved row plus its literal .reference edge. Its size and creator may
have been chosen long before this particular calling visit. -/
def references (C : Data d) : Entry C→List (Entry C)
  | ⟨0,_,_⟩ => []
  | ⟨k+1,b,s⟩ => (activeRefs s.exec.row).attach.map
    (fun j=>⟨k,b+1,VisitGaussianV0704Step16PairedTree.reference C s j⟩)

theorem trace_closed (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (k b : ℕ) (s : Paired C b k) (v q : Entry C)
    (hv : v∈trace C B g n k b s) (hq : q∈references C v) :
    q∈trace C B g n k b s := by
  apply VisitGaussianV0704NativeSubtrace.contained C B g n k b s v hv q
  rcases v with ⟨k',b',v⟩
  cases k' with
  | zero =>
    change q∈([] : List (Entry C)) at hq
    exact (List.not_mem_nil hq).elim
  | succ k' =>
    change q ∈ (activeRefs v.exec.row).attach.map
      (fun j=>⟨k',b'+1,VisitGaussianV0704Step16PairedTree.reference C v j⟩) at hq
    obtain ⟨i,hi,hei⟩:=List.mem_map.mp hq
    rw [←hei]
    change (⟨k',b'+1,VisitGaussianV0704Step16PairedTree.reference C v i⟩ : Entry C)∈
      trace C B g n (k'+1) b' v
    rw [trace,List.cons_append]
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i,hi,VisitGaussianV0704Step38FixedChildIndex.trace_root C B g n k' (b'+1)
      (VisitGaussianV0704Step16PairedTree.reference C v i)⟩

private theorem forest_closed (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (v q : Entry C) (hv : v∈forest C B g n X Z) (hq : q∈references C v) :
    q∈forest C B g n X Z := by
  obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
  exact List.mem_flatMap.mpr ⟨i,hi,trace_closed C B g n _ _ _ v q hv hq⟩

set_option maxHeartbeats 410000 in
/-- One fixed index in the original trace for every active reference
of a given fixed internal caller. Thus the same stored table address
feeds its actual return error for every realization. -/
theorem fixed (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ} (V : Tracked C P t g₁ g₂ b (k+1))
    (X : E) (j : I C B) (hV : ∀w,entryAt C B g (CNoise C P t g₁ g₂ w) X
      (CRoot C P t g₁ g₂ w) j=⟨k+1,b,V.run w⟩)
    (i : Ref V.cfg) :
    ∃ m : I C B,∀w,entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) m =
      ⟨k,b+1,VisitGaussianV0704Step16PairedTree.reference C (V.run w) (selectReference V i w)⟩ := by
  let N := CNoise C P t g₁ g₂
  let Z := CRoot C P t g₁ g₂
  let Y := fun w : Realization d=>entryAt C B g (N w) X (Z w) j
  let T := fun w : Realization d=>
    (⟨k,b+1,VisitGaussianV0704Step16PairedTree.reference C (V.run w) (selectReference V i w)⟩ : Entry C)
  have hT (w : Realization d) : T w∈references C (Y w) := by
    rw [show Y w=⟨k+1,b,V.run w⟩ from hV w]
    exact List.mem_map.mpr ⟨selectReference V i w,by simp,rfl⟩
  have hF (w : Realization d) : T w∈forest C B g (N w) X (Z w) :=
    forest_closed C B g (N w) X (Z w) (Y w) (T w) (List.get_mem _ _) (hT w)
  let w₀ : Realization d := fun _=>0
  obtain ⟨m,hm⟩:=VisitGaussianV0704Step38FixedChildIndex.index_of_mem C B g (N w₀) X (Z w₀) (hF w₀)
  obtain ⟨V',hV',_⟩:=VisitGaussianV0704Step34CursorTrace.reference C B bank V i
  have ht (w : Realization d) : label (T w)=label (T w₀) := by
    have hl (s : Realization d) : label (T s)=layout V'.cfg := by
      change layout (VisitGaussianV0704Step16PairedTree.reference C (V.run s) (selectReference V i s)).exec=_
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
end ColdStartV13.VisitGaussianV0704Step52FixedReferenceIndex
#print axioms ColdStartV13.VisitGaussianV0704Step52FixedReferenceIndex.fixed
