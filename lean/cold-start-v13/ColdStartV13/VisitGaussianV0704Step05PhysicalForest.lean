import ColdStartV13.VisitGaussianV0704Step04PhysicalTags
import ColdStartV13.VisitGaussianPhysicalLabels
import ColdStartV13.VisitGaussianV0704Step02PhysicalHistory

namespace ColdStartV13.VisitGaussianV0704Step05PhysicalForest
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeChildCylinder
open ColdStartV13.VisitGaussianOffTreeRequestLayout ColdStartV13.VisitGaussianPhysicalPrivateBlocks
open ColdStartV13.VisitGaussianPhysicalLabels ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitGaussianV0704Step02PhysicalHistory
noncomputable section
variable {d : ℕ}

private theorem packet_layout (C : Data d) (k : ℕ) {a b : Config C.p d}
    (h : layout a=layout b) : forMark C k a=forMark C k b := by
  have hPath : a.path=b.path := congrArg Layout.path h
  have hRefs:=VisitGaussianOffTreeLayout.active h
  unfold forMark
  simp only [hPath,referenceEntries,List.flatMap_map,hRefs]
  congr 1
  apply List.flatMap_congr
  intro r _
  have H := VisitGaussianOffTreeLayout.reference h r.1
  cases ha : referCfg a r.1 <;> cases hb : referCfg b r.1
  · rfl
  · simp only [ha,hb,Option.map_none,Option.map_some,reduceCtorEq] at H
  · simp only [ha,hb,Option.map_none,Option.map_some,reduceCtorEq] at H
  · simp only [ha,hb,Option.map_some] at H ⊢
    unfold fixedRequests
    exact requests_eq C.q C.L _ _ _ _ k (Option.some.inj H)

private theorem descend_task (C : Data d) (k : ℕ) (cfg : Config C.p d) (i : Clock C.p) :
    (descend C k cfg i).task=cfg.task := rfl

private theorem descend_layout (C : Data d) (k : ℕ) {a b : Config C.p d}
    (h : layout a=layout b) (i : Clock C.p) :
    layout (descend C k a i)=layout (outputCfg b (gridRows C.q C.L b 0 0) i) := by
  change layout (outputCfg a (generatedTable C.q C.L (fun _=>0) (fun _ _=>0) k a) i)=
    layout (outputCfg b (gridRows C.q C.L b 0 0) i)
  obtain ⟨S,G,e⟩ : ∃ S G,
      generatedTable C.q C.L (fun _=>0) (fun _ _=>0) k a=gridRows C.q C.L a S G := by
    unfold generatedTable
    exact ⟨_,_,rfl⟩
  rw [e]
  exact VisitGaussianOffTreeLayout.output C.q C.L h S G 0 0 i

/-- Read a physical-only chain in traversal order while preserving the
actual number of remaining levels. -/
def runChain (C : Data d) : ℕ→Config C.p d→List (Clock C.p)→Config C.p d
  | _,cfg,[] => cfg
  | 0,cfg,_::_ => cfg
  | k+1,cfg,j::l => runChain C k (descend C k cfg j) l

def nullChain (C : Data d) (cfg : Config C.p d) : List (Clock C.p)→Config C.p d
  | [] => cfg
  | j::l => nullChain C (outputCfg cfg (gridRows C.q C.L cfg 0 0) j) l

theorem layout_runChain (C : Data d) (n : ℕ) {a b : Config C.p d}
    (h : layout a=layout b) (l : List (Clock C.p)) (hl : l.length≤n) :
    layout (runChain C n a l)=layout (nullChain C b l) := by
  induction l generalizing n a b with
  | nil => cases n <;> exact h
  | cons j l ih =>
    have hp : 0<n := by simp only [List.length_cons] at hl;omega
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    exact ih k (descend_layout C k h j) (by simp only [List.length_cons] at hl;omega)

private theorem null_snoc (C : Data d) (cfg : Config C.p d) (l : List (Clock C.p)) (i : Clock C.p) :
    nullChain C cfg (l++[i]) =
      outputCfg (nullChain C cfg l) (gridRows C.q C.L (nullChain C cfg l) 0 0) i := by
  induction l generalizing cfg with
  | nil => rfl
  | cons j l ih => exact ih _

theorem null_nominal (C : Data d) (i : Clock C.p) (l : List (Clock C.p)) :
    nullChain C (nominal C i []) l.reverse=nominal C i l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.reverse_cons,null_snoc,ih,nominal]

private theorem visit_packet (C : Data d) (n : ℕ) (cfg : Config C.p d)
    (task : cfg.task=.physical) (l : List (Clock C.p)) (hl : l.length<n) :
    let s:=runChain C n cfg l
    (s.path,forMark C (n-(l.length+1)) s)∈packets C n cfg := by
  induction l generalizing n cfg with
  | nil =>
    cases n with
    | zero => simp at hl
    | succ n => exact List.mem_cons_self
  | cons j l ih =>
    have hp : 0<n := by omega
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    let ch:=descend C k cfg j
    have hCh : ch.task=.physical := task
    have hL : l.length<k := by simp only [List.length_cons] at hl;omega
    have hPk := ih k ch hCh hL
    have hSub : k+1-((j::l).length+1)=k-(l.length+1) := by simp only [List.length_cons];omega
    change (_,forMark C (k+1-((j::l).length+1)) (runChain C k ch l))∈_
    rw [hSub,packets]
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    exact ⟨j,by simp only [outputClocks,task,reduceCtorEq,ite_false,List.mem_finRange],hPk⟩

/-- All physical packets of the original run, in its reference-free
physical DFS order. Every individual packet contains its own full
auxiliary request subtrees and its own shift N. -/
def forest (C : Data d) : List (Packet C.p) :=
  (rootIndices C.p).flatMap (fun i=>packets C (C.k/2-1) (nominal C i []))

theorem forest_flat (C : Data d) :
    ((forest C).map Prod.snd).flatten=
      requests (physicalInternalConfigs (p:=C.p) (d:=d) C.q C.L
        (fun _=>0) (fun _ _=>0) (C.k/2-1) 0 0) := by
  change ((rootIndices C.p).flatMap (fun i=>packets C (C.k/2-1) (nominal C i []))).flatMap Prod.snd =
    ((rootIndices C.p).flatMap (fun i=>internalConfigs C.q C.L (fun _=>0) (fun _ _=>0)
      (C.k/2-1) (nominal C i []))).flatMap (fun cfg=>(requestRoles cfg.task).map
        (fun role=>(cfg.path,role)))
  simp only [List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  have ht : (nominal C i []).task≠.auxiliary := by
    change Task.physical≠Task.auxiliary
    decide
  have h := partition C (C.k/2-1) (nominal C i []) ht
  change _=requests (internalConfigs C.q C.L (fun _=>0) (fun _ _=>0) (C.k/2-1) (nominal C i []))
  exact h

theorem forest_disjoint (C : Data d) : ((forest C).map Prod.snd).Pairwise List.Disjoint := by
  have h := physicalRequests_distinct (p:=C.p) (d:=d) C.q C.L (fun _=>0) (fun _ _=>0)
    (C.k/2-1) 0 0
  rw [←forest_flat C] at h
  exact (List.nodup_flatten.mp h).2

theorem nominal_ready (C : Data d) (i : Clock C.p) (l : List (Clock C.p)) (hl : l.length<C.k/2) :
    Ready C l.length (C.k/2-(l.length+1)) (nominal C i l) := by
  induction l with
  | nil => exact VisitGaussianOffTreeLive.root C .physical 0 0 i
  | cons j l ih =>
    have h₀ : l.length<C.k/2 := by simp only [List.length_cons] at hl;omega
    have hp := ih h₀
    have he : C.k/2-(l.length+1)=(C.k/2-(l.length+2))+1 := by
      simp only [List.length_cons] at hl
      omega
    rw [he] at hp
    exact VisitGaussianOffTreeLive.output C hp 0 0 j

private theorem nominal_addr (C : Data d) (i : Clock C.p) (l : List (Clock C.p)) :
    (nominal C i l).path=nodePath i l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change Edge.output j.val::(nominal C i l).path=Edge.output j.val::nodePath i l
    exact congrArg (List.cons _) ih

/-- A physical packet indexed by published BFS occurs in the original
native DFS forest. Geometry may be represented with zero dummy
shifts, because exact original request addresses are fixed. -/
theorem published_mem (C : Data d) (x : Node C.p)
    (hx : x∈levels C.p (C.k/2-1)) :
    (addr x,forMark C (C.k/2-(x.2.length+2)) (nominal C x.1 x.2))∈forest C := by
  obtain ⟨hI,hlen⟩:=(levels_mem x).mp hx
  let l:=x.2.reverse
  let n:=C.k/2-1
  have hl : l.length<n := by simpa only [l,n,List.length_reverse] using hlen
  let A:=nominal C x.1 []
  let s:=runChain C n A l
  have h := visit_packet C n A rfl l hl
  have hL : layout s=layout (nominal C x.1 x.2) :=
    (layout_runChain C n (a:=A) (b:=A) rfl l hl.le).trans (congrArg layout (null_nominal C x.1 x.2))
  have hAddr : (nominal C x.1 x.2).path=addr x := nominal_addr C x.1 x.2
  have e : (n-(l.length+1))=C.k/2-(x.2.length+2) := by simp only [n,l,List.length_reverse];omega
  change (s.path,forMark C (n-(l.length+1)) s)∈packets C n A at h
  have hsPath : s.path=(nominal C x.1 x.2).path := congrArg Layout.path hL
  rw [e,packet_layout C _ hL,hsPath,hAddr] at h
  exact List.mem_flatMap.mpr ⟨x.1,hI,h⟩

end
end ColdStartV13.VisitGaussianV0704Step05PhysicalForest
#print axioms ColdStartV13.VisitGaussianV0704Step05PhysicalForest.forest_disjoint
#print axioms ColdStartV13.VisitGaussianV0704Step05PhysicalForest.published_mem
