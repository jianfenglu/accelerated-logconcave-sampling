import ColdStartV13.VisitTerminalAllLabels

namespace ColdStartV13.VisitEdropFrontierWeights
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.Quadrature
open ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableRead ColdStartV13.VisitTerminalAllLabels
noncomputable section
variable {p : ℕ}

/-- Physical weight of the literal root and ordered local path. -/
def nodeWeight (i : Clock p) (l : List (Clock p)) : ℝ :=
  fejer (gridN p) i*(l.map (outputWeight p)).prod

theorem nodeWeight_cons (i j : Clock p) (l : List (Clock p)) :
    nodeWeight i (j::l)=nodeWeight i l*outputWeight p j := by
  simp only [nodeWeight,List.map_cons,List.prod_cons]
  ring

/-- The actual recursive comparison list contains exactly the
right-depth nodes with their true product weights. -/
theorem frontier_spec (n : ℕ) (i : Clock p) (l : List (Clock p)) (c : ℝ) :
    ((i,l),c) ∈ frontier p n ↔ i∈rootIndices p ∧ l.length=n ∧ c=nodeWeight i l := by
  induction n generalizing i l c with
  | zero =>
    change ((i,l),c) ∈ (rootIndices p).map (fun j : Clock p=>((j,[]),fejer (gridN p) j)) ↔ _
    constructor
    · intro h
      obtain ⟨j,hj,he⟩ := List.mem_map.mp h
      have hi : j=i := congrArg (fun a : TypedWeighted p=>a.1.1) he
      have hl : ([] : List (Clock p))=l := congrArg (fun a : TypedWeighted p=>a.1.2) he
      have hc : fejer (gridN p) j=c := congrArg Prod.snd he
      subst i; subst l
      exact ⟨hj,rfl,by simpa [nodeWeight] using hc.symm⟩
    · rintro ⟨hi,hl,hc⟩
      have hl0 : l=[] := List.length_eq_zero_iff.mp hl
      subst l
      refine List.mem_map.mpr ⟨i,hi,?_⟩
      congr 1
      simpa [nodeWeight] using hc.symm
  | succ n ih =>
    change ((i,l),c) ∈ (frontier p n).flatMap
      (fun a=> (localWeights p).map fun j=>((a.1.1,j.1::a.1.2),a.2*j.2)) ↔ _
    constructor
    · intro h
      obtain ⟨⟨⟨k,a⟩,x⟩,ha,h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨j,y⟩,hy,he⟩ := List.mem_map.mp h
      obtain ⟨t,_,ht⟩ := List.mem_map.mp (show (j,y)∈
        (List.finRange ((2^p)^2+1)).map (fun t=> (t,outputWeight p t)) from hy)
      have hj : t=j := congrArg Prod.fst ht
      have hy' : outputWeight p t=y := congrArg Prod.snd ht
      have hi : k=i := congrArg (fun a : TypedWeighted p=>a.1.1) he
      have hl : j::a=l := congrArg (fun a : TypedWeighted p=>a.1.2) he
      have hc : x*y=c := congrArg Prod.snd he
      obtain ⟨hk,hn,hx⟩ := (ih k a x).1 ha
      subst t; subst y; subst i; subst l
      refine ⟨hk,by simp [hn],?_⟩
      rw [nodeWeight_cons,←hx]
      exact hc.symm
    · rintro ⟨hi,hl,hc⟩
      cases l with
      | nil => simp at hl
      | cons j a =>
        have hn : a.length=n := by simpa only [List.length_cons,Nat.succ.injEq] using hl
        have ha : ((i,a),nodeWeight i a)∈frontier p n := (ih i a (nodeWeight i a)).2 ⟨hi,hn,rfl⟩
        refine List.mem_flatMap.mpr ⟨((i,a),nodeWeight i a),ha,List.mem_map.mpr
          ⟨(j,outputWeight p j),?_,?_⟩⟩
        · unfold localWeights
          exact List.mem_map.mpr ⟨j,by simp,rfl⟩
        · rw [hc,nodeWeight_cons]

/-- Every exact scheduler physical coefficient is the product on the
actual labelled comparison path; no uniqueness of the weights is assumed. -/
theorem listed_weight {h : ℕ} (i : Clock p) (l : List (Clock p)) (c : ℝ)
    (hc : (ComparisonTableTree.Frame.nodePath i l,c)∈physicalWeights p (h+1)) :
    i∈rootIndices p ∧ l.length<h ∧ c=nodeWeight i l := by
  rw [physicalWeights_frontiers] at hc
  obtain ⟨a,ha,hList⟩ := List.mem_flatten.mp hc
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ha
  rw [←frontier_label] at hList
  obtain ⟨⟨⟨k,v⟩,u⟩,hEntry,hEq⟩ := List.mem_map.mp hList
  have hPath : ComparisonTableTree.Frame.nodePath k v=ComparisonTableTree.Frame.nodePath i l := congrArg Prod.fst hEq
  have hC : u=c := congrArg Prod.snd hEq
  obtain ⟨hk,hv⟩ := label_unique k i v l hPath
  subst i
  subst l
  obtain ⟨hi,hlen,hu⟩ := (frontier_spec n k v u).1 hEntry
  exact ⟨hi,by have hk := List.mem_range.mp hn; omega,hC ▸ hu⟩

end
end ColdStartV13.VisitEdropFrontierWeights
#print axioms ColdStartV13.VisitEdropFrontierWeights.frontier_spec
#print axioms ColdStartV13.VisitEdropFrontierWeights.listed_weight
