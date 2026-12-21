import ColdStartV13.VisitEdropFrontierWeights

namespace ColdStartV13.VisitEdropFrontierNoDup
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableRead ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitEdropFrontierWeights
noncomputable section

def nodes (p n : ℕ) : List (Node p) := (frontier p n).map Prod.fst
def allNodes (p h : ℕ) : List (Node p) := (List.range h).flatMap (nodes p)

theorem nodes_succ (p n : ℕ) :
    nodes p (n+1)=(nodes p n).flatMap (fun a=>
      (List.finRange ((2^p)^2+1)).map (fun j=>(a.1,j::a.2))) := by
  change ((nextNodes p (frontier p n)).map Prod.fst) = _
  simp only [nodes,nextNodes,localWeights,List.map_flatMap,List.flatMap_map,
    List.map_map,Function.comp_def]

theorem nodes_mem {p n : ℕ} (i : Clock p) (l : List (Clock p)) :
    (i,l)∈nodes p n ↔ i∈rootIndices p ∧ l.length=n := by
  rw [nodes,List.mem_map]
  constructor
  · rintro ⟨⟨⟨j,a⟩,c⟩,ha,hEq⟩
    have h : (j,a)=(i,l) := hEq
    have hi : j=i := congrArg (fun x : Node p=>x.1) h
    have hl : a=l := congrArg (fun x : Node p=>x.2) h
    subst i; subst l
    exact ⟨((frontier_spec n j a c).1 ha).1,((frontier_spec n j a c).1 ha).2.1⟩
  · rintro ⟨hi,hl⟩
    exact ⟨((i,l),nodeWeight i l),(frontier_spec n i l _).2 ⟨hi,hl,rfl⟩,rfl⟩

theorem nodes_nodup (p n : ℕ) : (nodes p n).Nodup := by
  induction n with
  | zero =>
    change (((rootIndices p).map (fun j : Clock p=>((j,[]),ColdStartV13.Quadrature.fejer (gridN p) j))).map Prod.fst).Nodup
    rw [List.map_map]
    exact List.Nodup.map (fun _ _ h=>congrArg Prod.fst h) ((List.nodup_finRange _).filter _)
  | succ n ih =>
    rw [nodes_succ,List.nodup_flatMap]
    refine ⟨?_,?_⟩
    · intro a _
      apply List.Nodup.map _ (List.nodup_finRange _)
      intro j k h
      exact (List.cons.inj (congrArg Prod.snd h)).1
    · apply ih.imp
      intro a b hab v hv hv'
      obtain ⟨j,_,hj⟩ := List.mem_map.mp hv
      obtain ⟨k,_,hk⟩ := List.mem_map.mp hv'
      have he := hj.trans hk.symm
      have hFirst := congrArg (fun x : Node p=>x.1) he
      change a.1=b.1 at hFirst
      have hSecond := congrArg (fun x : Node p=>x.2) he
      change j::a.2=k::b.2 at hSecond
      exact hab (Prod.ext hFirst (List.cons.inj hSecond).2)

theorem allNodes_mem {p h : ℕ} (i : Clock p) (l : List (Clock p)) :
    (i,l)∈allNodes p h ↔ i∈rootIndices p ∧ l.length<h := by
  unfold allNodes
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨n,hn,hm⟩
    obtain ⟨hi,hl⟩ := (nodes_mem i l).1 hm
    exact ⟨hi,hl.symm ▸ List.mem_range.mp hn⟩
  · rintro ⟨hi,hl⟩
    exact ⟨l.length,List.mem_range.mpr hl,(nodes_mem i l).2 ⟨hi,rfl⟩⟩

theorem allNodes_nodup (p h : ℕ) : (allNodes p h).Nodup := by
  unfold allNodes
  apply List.nodup_flatMap.mpr
  refine ⟨fun n _=>nodes_nodup p n,?_⟩
  apply (List.nodup_range (n:=h)).imp
  intro a b hab z ha hb
  exact hab (((nodes_mem z.1 z.2).1 ha).2.symm.trans ((nodes_mem z.1 z.2).1 hb).2)

end
end ColdStartV13.VisitEdropFrontierNoDup
#print axioms ColdStartV13.VisitEdropFrontierNoDup.nodes_nodup
#print axioms ColdStartV13.VisitEdropFrontierNoDup.allNodes_mem
#print axioms ColdStartV13.VisitEdropFrontierNoDup.allNodes_nodup
