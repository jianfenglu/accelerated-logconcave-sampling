import ColdStartV13.VisitGaussianV0704Step34CursorTrace
import ColdStartV13.VisitGaussianV0704Step20WeightedIndex

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
namespace ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianNativeAllCalls
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianV0704Step17FixedTrace ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step34CursorTrace ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGaussianSupply WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

private theorem distinct_forest (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (n : Noise C.p d) (X Z : E) :
    ((forest C B g n X Z).map (Layout.path ∘ label)).Nodup := by
  have e : (forest C B g n X Z).map (Layout.path ∘ label)=
      (physicalInternalConfigs C.q C.L g n (C.k/2) (ofLp X) (ofLp Z)).map Config.path := by
    have hp : C.k/2-1+1=C.k/2 := by have := C.k16;omega
    rw [←hp]
    unfold forest physicalInternalConfigs
    simp only [List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    let s := VisitGaussianV0704Step16PairedTree.root C X Z .physical i
    have he : (trace C B g n (C.k/2-1) 0 s).map execRead =
        calls C.q C.L g n (C.k/2-1) s.exec := trace_exec C B g n _ _ s
    have hl := layouts C.q C.L g g n n (C.k/2-1) (s:=s.exec) (s':=s.exec) rfl
    have hmap := congrArg (List.map Layout.path) hl
    simp only [List.map_map] at hmap
    change (trace C B g n (C.k/2-1) 0 s).map (Layout.path ∘ label)=_
    rw [show (Layout.path ∘ label : Entry C→List (Edge C.p))=
      (Config.path ∘ Prod.snd) ∘ execRead from rfl,←List.map_map,he]
    exact hmap
  rw [e]
  exact physical_paths_distinct C.q C.L g n (C.k/2) (ofLp X) (ofLp Z)

private theorem unique_by_path (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (n : Noise C.p d) (X Z : E) {u v : Entry C}
    (hu : u∈forest C B g n X Z) (hv : v∈forest C B g n X Z)
    (he : (label u).path=(label v).path) : u=v := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hu
  obtain ⟨j,hj⟩:=List.mem_iff_get.mp hv
  subst u v
  let paths := (forest C B g n X Z).map (Layout.path ∘ label)
  have hd : paths.Nodup := distinct_forest C B g n X Z
  let i' : Fin paths.length := ⟨i.val,by simpa only [paths,List.length_map] using i.isLt⟩
  let j' : Fin paths.length := ⟨j.val,by simpa only [paths,List.length_map] using j.isLt⟩
  have h : paths.get i'=paths.get j' := by
    simp only [paths,i',j',List.get_eq_getElem,List.getElem_map,Function.comp_apply]
    exact he
  have eq : i'=j' := hd.injective_get h
  have hij : i=j := Fin.ext (congrArg (Fin.val : Fin paths.length→ℕ) eq)
  exact congrArg (forest C B g n X Z).get hij

/-- Pointwise alignment of the deterministic visit index and the
actual cursor for *all* realizations. The same finite index can now
be used for L² maxima and creator stamps, rather than choosing an
index after seeing its random numerical state. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) :
    ∃ k b,∃ V : Tracked C P t g₁ g₂ b k,
      ∀ w,entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) j=⟨k,b,V.run w⟩ := by
  let n := CNoise C P t g₁ g₂
  let Z := CRoot C P t g₁ g₂
  let w₀ : Realization d := fun _=>0
  let wj := fun w=>entryAt C B g (n w) X (Z w) j
  have hm (w : Realization d) : wj w∈forest C B g (n w) X (Z w) := List.get_mem _ _
  obtain ⟨i,hi,hCall⟩:=List.mem_flatMap.mp (hm w₀)
  obtain ⟨k,b,V,e,h⟩:=cover C B bank g (C.k/2-1) 0
    (VisitGaussianV0704Step34CursorTrace.root C X P t g₁ g₂ i) w₀ (wj w₀) hCall
  refine ⟨k,b,V,?_⟩
  intro w
  have hf : (⟨k,b,V.run w⟩ : Entry C)∈forest C B g (n w) X (Z w) :=
    List.mem_flatMap.mpr ⟨i,hi,h w⟩
  have hl x : label (wj x)=label ((nominal C B).get j) := at_label C B g (n x) X (Z x) j
  have hk : label (⟨k,b,V.run w⟩ : Entry C)=label ⟨k,b,V.run w₀⟩ :=
    (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w).trans (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w₀).symm
  have hp : label (wj w)=label ⟨k,b,V.run w⟩ :=
    (hl w).trans ((hl w₀).symm.trans ((congrArg VisitGaussianV0704Step20WeightedIndex.label e).trans hk.symm))
  exact unique_by_path C B g (n w) X (Z w) (hm w) hf (congrArg Layout.path hp)

end
end ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
#print axioms ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.actual
