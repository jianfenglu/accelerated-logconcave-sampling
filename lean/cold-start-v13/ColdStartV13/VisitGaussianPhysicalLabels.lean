import ColdStartV13.ComparisonTableRead

namespace ColdStartV13.VisitGaussianPhysicalLabels
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableRead
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitProjectionWeights
noncomputable section

def level (p : ℕ) : ℕ→List (Node p)
  | 0 => (rootIndices p).map (fun i=>(i,[]))
  | k+1 => (level p k).flatMap (fun a=>
    (List.finRange ((2^p)^2+1)).map (fun j=>(a.1,j::a.2)))

/-- Exactly the physical projection order, already parent first.
The value of a weight is not used to identify a node. -/
def levels (p : ℕ) : ℕ→List (Node p)
  | 0 => []
  | n+1 => levels p n ++ level p n

theorem level_frontier (p k : ℕ) :
    level p k=(ComparisonTableRead.frontier p k).map Prod.fst := by
  induction k with
  | zero => simp [level,ComparisonTableRead.frontier,rootNodes,List.map_map,Function.comp_def]
  | succ k ih =>
    rw [level,ih,ComparisonTableRead.frontier,nextNodes,List.map_flatMap,List.flatMap_map]
    simp only [localWeights,List.map_map,Function.comp_def]

theorem levels_range (p n : ℕ) :
    levels p n=(List.range n).flatMap (level p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [levels,ih,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem level_mem {p k : ℕ} (a : Node p) :
    a∈level p k ↔ a.1∈rootIndices p ∧ a.2.length=k := by
  induction k generalizing a with
  | zero =>
    rcases a with ⟨i,l⟩
    cases l <;> simp [level]
  | succ k ih =>
    rcases a with ⟨i,l⟩
    cases l with
    | nil =>
      simp [level]
    | cons j l =>
      constructor
      · intro h
        obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp h
        obtain ⟨v,_,he⟩:=List.mem_map.mp hm
        have hroot : a.1=i := (congrArg Prod.fst he)
        have hpath : a.2=l := (List.cons.inj (congrArg Prod.snd he)).2
        obtain ⟨h,hlen⟩ := (ih a).mp ha
        exact ⟨hroot ▸ h,by rw [List.length_cons,←hpath,hlen]⟩
      · intro h
        apply List.mem_flatMap.mpr
        refine ⟨(i,l),(ih (i,l)).mpr ⟨h.1,?_⟩,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩
        simpa only [List.length_cons,Nat.succ.injEq] using h.2

theorem levels_mem {p n : ℕ} (a : Node p) :
    a∈levels p n ↔ a.1∈rootIndices p ∧ a.2.length<n := by
  rw [levels_range,List.mem_flatMap]
  constructor
  · rintro ⟨k,hk,ha⟩
    obtain ⟨h,e⟩:=(level_mem a).mp ha
    exact ⟨h,e.trans_lt (List.mem_range.mp hk)⟩
  · intro ha
    exact ⟨a.2.length,List.mem_range.mpr ha.2,(level_mem a).mpr ⟨ha.1,rfl⟩⟩

theorem level_nodup (p k : ℕ) : (level p k).Nodup := by
  induction k with
  | zero =>
    exact (((List.nodup_finRange _).filter _).map
      (show Function.Injective (fun i : Clock p=>(i,([] : List (Clock p)))) from
        fun _ _ h=>congrArg Prod.fst h))
  | succ n ih =>
    rw [level,List.nodup_flatMap]
    refine ⟨?_,ih.imp ?_⟩
    · intro a _
      exact (List.nodup_finRange _).map (fun _ _ h=>List.cons.inj (congrArg Prod.snd h) |>.1)
    · intro a b hne c hc hd
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hc
      obtain ⟨j,_,he⟩:=List.mem_map.mp hd
      exact hne (Prod.ext (congrArg Prod.fst he).symm (List.cons.inj (congrArg Prod.snd he)).2.symm)

theorem levels_nodup (p n : ℕ) : (levels p n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [levels]
    refine ih.append (level_nodup p n) ?_
    intro a ha hb
    have h := (levels_mem a).mp ha
    have e := (level_mem a).mp hb
    omega

def addr {p : ℕ} (a : Node p) : List (Edge p) := nodePath a.1 a.2

theorem addr_injective {p : ℕ} : Function.Injective (@addr p) := by
  rintro ⟨i,l⟩ ⟨j,l'⟩
  change nodePath i l=nodePath j l'→_
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil =>
      intro h
      exact Prod.ext (Fin.ext (Edge.root.inj (List.cons.inj h).1)) rfl
    | cons k l' =>
      intro h
      cases (List.cons.inj h).1
  | cons k l ih =>
    cases l' with
    | nil =>
      intro h
      cases (List.cons.inj h).1
    | cons k' l' =>
      intro h
      have h₀ := Fin.ext (Edge.output.inj (List.cons.inj h).1)
      have h₁ := ih l' (List.cons.inj h).2
      have hii : i=j := congrArg Prod.fst h₁
      have hll : l=l' := congrArg Prod.snd h₁
      exact Prod.ext hii (congrArg₂ List.cons h₀ hll)

theorem physical_order (p n : ℕ) :
    (levels p n).map addr=(physicalWeights p (n+1)).map Prod.fst := by
  rw [levels_range,physicalWeights_frontiers,List.map_flatMap,List.flatten_eq_flatMap,
    List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro k _
  simp only [level_frontier,←frontier_label,id_eq,List.map_map,
    Function.comp_def,addr,label]

open Classical in
/-- Every ancestor is genuinely available in the prefix before this
mark: comparing addresses, not use of a replacement history. -/
theorem before {p n : ℕ} (a b : Node p)
    (ha : a∈levels p n) (hb : b∈levels p n) (hl : a.2.length<b.2.length) :
    (levels p n).idxOf a < (levels p n).idxOf b := by
  induction n with
  | zero => simp [levels] at ha
  | succ n ih =>
    have h₁ : a∈levels p n := by
      have e := (levels_mem a).mp ha
      have f := (levels_mem b).mp hb
      exact (levels_mem a).mpr ⟨e.1,by omega⟩
    rw [levels,List.idxOf_append_of_mem h₁]
    by_cases h₂:b∈levels p n
    · rw [List.idxOf_append_of_mem h₂]
      exact ih h₁ h₂
    · rw [List.idxOf_append_of_notMem h₂]
      exact (List.idxOf_lt_length_of_mem h₁).trans_le (Nat.le_add_right _ _)

end
end ColdStartV13.VisitGaussianPhysicalLabels
#print axioms ColdStartV13.VisitGaussianPhysicalLabels.physical_order
#print axioms ColdStartV13.VisitGaussianPhysicalLabels.levels_nodup
#print axioms ColdStartV13.VisitGaussianPhysicalLabels.before
