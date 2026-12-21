import ColdStartV13.VisitGaussianOffTreeCompareSupport
import ColdStartV13.VisitGaussianOffTreeLive
import ColdStartV13.VisitGaussianOffTreeChildCylinder

namespace ColdStartV13.VisitGaussianV0704Step29AncestorRequests
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareSupport
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeRequestLayout
noncomputable section
variable {d : ℕ}
abbrev Slot (p : ℕ) := List (Edge p)×NoiseRole

private def blank {p : ℕ} : Noise p d := fun _ _=>0
private def g0 : Vec d→Vec d := fun _=>0

/-- Only the current call's unconditioned primitives and complete
reference calls enter the child's new stored numerical table. No
output child is consulted to form it. The cached physical port stays
outside this list, just as in the true request trace. -/
def paidHere (C : Data d) (k : ℕ) (cfg : Config C.p d) : List (Slot C.p) :=
  requests [cfg] ++ (referenceEntries cfg).flatMap
    (fun q=>(q.2.map (nativeSupport C k)).getD [])

def nextSlots (C : Data d) (k : ℕ) (cfg : Config C.p d) : List (Slot C.p) :=
  (outputClocks C.p cfg.task).flatMap (fun i=>
    nativeSupport C k (outputCfg cfg (generatedTable C.q C.L g0 blank k cfg) i))

/-- The exact DFS request list splits before its output calls, even
when the current node is itself an auxiliary child. -/
theorem split (C : Data d) (k : ℕ) (cfg : Config C.p d) :
    nativeSupport C (k+1) cfg=paidHere C k cfg++nextSlots C k cfg := by
  change VisitGaussianOffTreeChildCylinder.fixedRequests C (k+1) cfg = _
  rw [←VisitGaussianOffTreeChildCylinder.flatten C k cfg]
  change ((requestRoles cfg.task).map (fun role=>(cfg.path,role))) ++
    (childEntries C.q C.L g0 blank k cfg).flatMap
      (fun q=>(q.2.map (nativeSupport C k)).getD []) = _
  simp only [paidHere,nextSlots,requests,List.flatMap_singleton,childEntries,List.flatMap_append,
    List.flatMap_map,Option.map_some,Option.getD_some,List.append_assoc]

theorem paid_here_nodup (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (R : Ready C b (k+1) cfg) : (paidHere C k cfg).Nodup := by
  have h : (nativeSupport C (k+1) cfg).Nodup := requests_nodup C R g0 blank
  rw [split C k cfg] at h
  exact (List.nodup_append'.mp h).1

theorem current_mem {C : Data d} {k : ℕ} {cfg : Config C.p d} (q : NoiseRole)
    (hq : q∈requestRoles cfg.task) : (cfg.path,q)∈paidHere C k cfg := by
  have hm : (cfg.path,q)∈(requestRoles cfg.task).map (fun role=>(cfg.path,role)) :=
    List.mem_map.mpr ⟨q,hq,rfl⟩
  apply List.mem_append_left
  simpa only [requests,List.flatMap_singleton] using hm

theorem reference_mem (C : Data d) (k : ℕ) (cfg ref : Config C.p d)
    (a : Addr C.p×ℝ) (ha : a∈activeRefs cfg.row)
    (he : referCfg cfg a.1=some ref) :
    ∀ q∈nativeSupport C k ref,q∈paidHere C k cfg := by
  intro q hq
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  have hA : (Edge.reference a.1,some ref)∈referenceEntries cfg := by
    unfold referenceEntries
    exact List.mem_map.mpr ⟨a,ha,by simp only [he]⟩
  exact ⟨_,hA,by simpa only [Option.map_some,Option.getD_some] using hq⟩

private theorem next_subset (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (i : Clock C.p) (hi : i∈outputClocks C.p cfg.task) :
    ∀ q∈nativeSupport C k (outputCfg cfg (gridRows C.q C.L cfg 0 0) i),
      q∈nextSlots C k cfg := by
  intro q hq
  have hT : ∃ S G,generatedTable C.q C.L g0 blank k cfg=gridRows C.q C.L cfg S G := by
    unfold generatedTable
    exact ⟨_,_,rfl⟩
  obtain ⟨S,G,hT⟩:=hT
  have he : layout (outputCfg cfg (gridRows C.q C.L cfg 0 0) i)=
      layout (outputCfg cfg (generatedTable C.q C.L g0 blank k cfg) i) := by
    rw [hT]
    exact VisitGaussianOffTreeLayout.output C.q C.L rfl 0 0 S G i
  have hA : nativeSupport C k (outputCfg cfg (gridRows C.q C.L cfg 0 0) i) =
      nativeSupport C k (outputCfg cfg (generatedTable C.q C.L g0 blank k cfg) i) :=
    requests_eq C.q C.L g0 g0 blank blank k he
  exact List.mem_flatMap.mpr ⟨i,hi,hA ▸ hq⟩

theorem output_disjoint (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (R : Ready C b (k+1) cfg) (i : Clock C.p) (hi : i∈outputClocks C.p cfg.task) :
    (paidHere C k cfg).Disjoint
      (nativeSupport C k (outputCfg cfg (gridRows C.q C.L cfg 0 0) i)) := by
  have h : (nativeSupport C (k+1) cfg).Nodup := requests_nodup C R g0 blank
  rw [split C k cfg] at h
  have hd := (List.nodup_append'.mp h).2.2
  exact List.disjoint_left.mpr (fun q hp hq=> (List.disjoint_left.mp hd) hp
    (next_subset C k cfg i hi q hq))

/-- History's list is exactly the exposed ancestor portions. It is
stable under entering a reference, and accrues the preceding parent
clock packet when entering an output. Every visited private subtree
stays outside the history witness. -/
structure Ownership (C : Data d) (k : ℕ) (cfg : Config C.p d) (past : List (Slot C.p)) : Prop where
  distinct : past.Nodup
  separated : past.Disjoint (nativeSupport C k cfg)

theorem empty (C : Data d) (k : ℕ) (cfg : Config C.p d) : Ownership C k cfg [] :=
  ⟨by simp,by simp⟩

theorem through_reference (C : Data d) {k : ℕ} {s s' : State C.p d}
    {past : List (Slot C.p)} (H : Ownership C (k+1) s.cfg past)
    (r : Addr C.p×ℝ) (hr : r∈activeRefs s.cfg.row) (he : reference s r.1=some s') :
    Ownership C k s'.cfg past :=
  ⟨H.distinct,List.disjoint_left.mpr (fun _ hp hq=>
    (List.disjoint_left.mp H.separated) hp (reference_subset C k s s' r hr he _ hq))⟩

theorem through_output (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    {past : List (Slot C.p)} (H : Ownership C (k+1) cfg past)
    (R : Ready C b (k+1) cfg) (i : Clock C.p) (hi : i∈outputClocks C.p cfg.task) :
    Ownership C k (outputCfg cfg (gridRows C.q C.L cfg 0 0) i) (past++paidHere C k cfg) := by
  have past_paid : past.Disjoint (paidHere C k cfg) :=
    List.disjoint_left.mpr (fun _ hp hq=> (List.disjoint_left.mp H.separated) hp
      (by rw [split C k cfg];exact List.mem_append_left _ hq))
  refine ⟨List.nodup_append'.mpr ⟨H.distinct,paid_here_nodup C R,past_paid⟩,?_⟩
  apply List.disjoint_left.mpr
  intro a hA hQ
  rcases List.mem_append.mp hA with hP|hP
  · exact (List.disjoint_left.mp H.separated) hP
      (by rw [split C k cfg];exact List.mem_append_right _ (next_subset C k cfg i hi _ hQ))
  · exact (List.disjoint_left.mp (output_disjoint C R i hi)) hP hQ

end
end ColdStartV13.VisitGaussianV0704Step29AncestorRequests
#print axioms ColdStartV13.VisitGaussianV0704Step29AncestorRequests.through_reference
#print axioms ColdStartV13.VisitGaussianV0704Step29AncestorRequests.through_output
