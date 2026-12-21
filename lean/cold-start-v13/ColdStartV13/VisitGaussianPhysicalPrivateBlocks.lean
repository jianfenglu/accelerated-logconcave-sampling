import ColdStartV13.VisitGaussianOffTreeChildCylinder

namespace ColdStartV13.VisitGaussianPhysicalPrivateBlocks
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeChildCylinder
noncomputable section
variable {d : ℕ}

abbrev Packet (p : ℕ) := List (Edge p) × List (Request p)
private def g0 : Vec d→Vec d := fun _=>0
private def blank {p : ℕ} : Noise p d := fun _ _=>0

/-- Source requests needed exclusively for this physical mark:
one actual shift innovation plus every descendant of the actual
auxiliary references, but none of the physical output subtrees. -/
def forMark (C : Data d) (k : ℕ) (cfg : Config C.p d) : List (Request C.p) :=
  (cfg.path,.shift) :: (referenceEntries cfg).flatMap
    (fun c=>(c.2.map (fixedRequests C k)).getD [])

def descend (C : Data d) (k : ℕ) (cfg : Config C.p d) (i : Clock C.p) : Config C.p d :=
  outputCfg cfg (generatedTable C.q C.L g0 blank k cfg) i

/-- Deterministic parent-first ordering of physical marks. This
orders causal revelation, not the projection coordinates; the latter
can be permuted by the native path labels afterward. -/
def packets (C : Data d) : ℕ→Config C.p d→List (Packet C.p)
  | 0,_ => []
  | k+1,cfg =>
    (cfg.path,forMark C k cfg) ::
      (outputClocks C.p cfg.task).flatMap (fun i=>packets C k (descend C k cfg i))

theorem requests_succ (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (ht : cfg.task≠.auxiliary) :
    fixedRequests C (k+1) cfg =
      forMark C k cfg ++ (outputClocks C.p cfg.task).flatMap (fun i=>fixedRequests C k (descend C k cfg i)) := by
  rw [←VisitGaussianOffTreeChildCylinder.flatten C k cfg]
  change ((requestRoles cfg.task).map (fun role=>(cfg.path,role))) ++
    (childEntries C.q C.L g0 blank k cfg).flatMap
      (fun c=>(c.2.map (fixedRequests C k)).getD []) = _
  simp only [requestRoles,ht,ite_false,List.map_singleton,childEntries,
    List.flatMap_append,List.flatMap_map,Option.map_some,Option.getD_some,
    forMark,descend,List.cons_append,List.nil_append]

/-- A private elementary vector can feed only one physical W packet.
The partition is exactly the original finite request list, including
all references but not the revealed cache roles. -/
theorem partition (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (ht : cfg.task≠.auxiliary) :
    ((packets C k cfg).map Prod.snd).flatten=fixedRequests C k cfg := by
  induction k generalizing cfg with
  | zero => rfl
  | succ k ih =>
    rw [packets,requests_succ C k cfg ht]
    change forMark C k cfg ++
        (((outputClocks C.p cfg.task).flatMap (fun i=>packets C k (descend C k cfg i))).flatMap Prod.snd) =
      forMark C k cfg ++ (outputClocks C.p cfg.task).flatMap (fun i=>fixedRequests C k (descend C k cfg i))
    rw [List.flatMap_assoc]
    apply congrArg (fun tail=>forMark C k cfg ++ tail)
    apply List.flatMap_congr
    intro i _
    exact ih (descend C k cfg i) ht

theorem distinct (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (h : Ready C b k cfg) (ht : cfg.task≠.auxiliary) :
    ((packets C k cfg).map Prod.snd).Pairwise List.Disjoint := by
  have he := partition C k cfg ht
  have hn : (fixedRequests C k cfg).Nodup := requests_nodup C h g0 blank
  rw [←he] at hn
  exact (List.nodup_flatten.mp hn).2

end
end ColdStartV13.VisitGaussianPhysicalPrivateBlocks
#print axioms ColdStartV13.VisitGaussianPhysicalPrivateBlocks.partition
#print axioms ColdStartV13.VisitGaussianPhysicalPrivateBlocks.distinct
