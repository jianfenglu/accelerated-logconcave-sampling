import ColdStartV13.VisitGaussianV0704Step72WeightedSameTape
import ColdStartV13.VisitGaussianPhysicalBranch

open private ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path
  from ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
open private ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry
  from ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
namespace ColdStartV13.VisitGaussianV0704Step73PhysicalLeafOccurrence

open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianV0704Step13NativeError (execOut)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianV0704Step17FixedTrace ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS (rank rank_actual)
open ColdStartV13.VisitGaussianV0704Step72WeightedSameTape (Leaf IsPhysical)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.ComparisonTableRead WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

private theorem forest_output_closed (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) {l c : ℕ} (z : Paired C c (l+1)) (h : (⟨l+1,c,z⟩ : Entry C)∈forest C B g n X Z)
    (i : Clock C.p) (hi : i∈outputClocks C.p z.exec.task) :
    (⟨l,c+1,VisitGaussianV0704Step16PairedTree.output C B g n z i⟩ : Entry C)∈forest C B g n X Z := by
  apply VisitGaussianV0704Step38FixedChildIndex.forest_closed C B g n X Z _ _ h
  exact List.mem_map.mpr ⟨i,hi,rfl⟩

private theorem exec_task (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (i : Clock C.p) (l : List (Clock C.p)) :
    (execAt C g n X Z i l).task=.physical := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

/-- A published typed physical path is a literal output-only native
occurrence in the very same pair of traversals, with the same
executed and comparison tables on both sides. -/
theorem same (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length<C.k/2) :
    ∃ v∈forest C B g n X Z,v.1=C.k/2-1-l.length ∧
      v.2.2.exec=execAt C g n X Z i l ∧ v.2.2.cmp=stateAt C B n X Z i l := by
  induction l with
  | nil =>
    let s := VisitGaussianV0704Step16PairedTree.root C X Z .physical i
    refine ⟨⟨C.k/2-1,0,s⟩,List.mem_flatMap.mpr ⟨i,hi,?_⟩,rfl,rfl,rfl⟩
    exact VisitGaussianV0704Step38FixedChildIndex.trace_root C B g n (C.k/2-1) 0 s
  | cons j l IH =>
    have h₀ : l.length<C.k/2 := by simp only [List.length_cons] at hl;omega
    obtain ⟨⟨k,b,s⟩,hs,hR,he,hc⟩:=IH h₀
    have hK : 0<k := by simp only [List.length_cons] at hl;change k=C.k/2-1-l.length at hR;omega
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hK.ne'
    have hi' : j∈outputClocks C.p s.exec.task := by
      rw [he,exec_task]
      simp only [VisitNoisePathTrace.outputClocks,reduceCtorEq,ite_false,List.mem_finRange]
    let v:=VisitGaussianV0704Step16PairedTree.output C B g n s j
    refine ⟨⟨k,b+1,v⟩,forest_output_closed C B g n X Z s hs j hi',?_,?_,?_⟩
    · change k+1=C.k/2-1-l.length at hR
      simp only [List.length_cons]
      omega
    · have hk : k=C.k/2-(l.length+2) := by change k+1=C.k/2-1-l.length at hR;omega
      change execOut C g n k s.exec j=_
      rw [he,hk,execAt]
      rfl
    · have hk : k=C.k/2-(l.length+2) := by change k+1=C.k/2-1-l.length at hR;omega
      have hV : VisitGaussianOffTreeSolve.Valid C s.cmp.cfg.row.radius
          (radiusRatio C s.cmp) s.cmp.cfg.row.speed := valid C s.hCmp
      unfold stateAt
      rw [←hc,dite_eq_left hV,←hk]
      rfl

/-- Match the physical label to the exact finite terminal index
once, for all realizations. This is not just a matching aggregate
law; the terminal comparison evaluator is the same native row. -/
theorem fixed_leaf (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length=C.k/2-1) :
    ∃ j : Leaf C B,IsPhysical j ∧ ∀ w : Realization d,
      let n:=CNoise C P t g₁ g₂ w
      let z:=CRoot C P t g₁ g₂ w
      (ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j.val w).2.2.exec=execAt C g n X z i l ∧
      (ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j.val w).2.2.cmp=stateAt C B n X z i l := by
  let w₀ : Realization d:=fun _=>0
  let n:=CNoise C P t g₁ g₂
  let z:=CRoot C P t g₁ g₂
  have hlo : l.length<C.k/2 := by have := C.k16;omega
  obtain ⟨v,hv,rk,he,hc⟩:=same C B g (n w₀) X (z w₀) i hi l hlo
  obtain ⟨j,hJ⟩:=VisitGaussianV0704Step38FixedChildIndex.index_of_mem C B g (n w₀) X (z w₀) hv
  have rank₀ : rank j=0 := by
    have a := rank_actual C B g (n w₀) X (z w₀) j
    rw [hJ,rk,hl,Nat.sub_self] at a
    exact a.symm
  have hL₀ := at_label C B g (n w₀) X (z w₀) j
  rw [hJ] at hL₀
  have hLab (w) : (label (entryAt C B g (n w) X (z w) j)).path=nodePath i l := by
    have hL := at_label C B g (n w) X (z w) j
    exact (congrArg Layout.path (hL.trans hL₀.symm)).trans
      ((congrArg Config.path he).trans (terminal C B g (n w₀) X (z w₀) i l hlo).1)
  refine ⟨⟨j,rank₀⟩,?_,?_⟩
  · have h := congrArg Layout.task hL₀
    change v.2.2.exec.task=((nominal C B).get j).2.2.exec.task at h
    change ((nominal C B).get j).2.2.exec.task=.physical
    rw [←h,he,exec_task]
  · intro w n' z'
    obtain ⟨u,hu,_,he',hc'⟩:=same C B g n' X z' i hi l hlo
    have hL : (label u).path=nodePath i l :=
      (congrArg Config.path he').trans (terminal C B g n' X z' i l hlo).1
    have e := ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path
      C B g n' X z' (List.get_mem _ _) hu ((hLab w).trans hL.symm)
    change ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w=u at e
    rw [e]
    exact ⟨he',hc'⟩

end
end ColdStartV13.VisitGaussianV0704Step73PhysicalLeafOccurrence
#print axioms ColdStartV13.VisitGaussianV0704Step73PhysicalLeafOccurrence.same
#print axioms ColdStartV13.VisitGaussianV0704Step73PhysicalLeafOccurrence.fixed_leaf
