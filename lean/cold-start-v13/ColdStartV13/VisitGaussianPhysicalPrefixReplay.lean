import ColdStartV13.VisitGaussianPhysicalLabels
import ColdStartV13.VisitGaussianPhysicalReplayW

namespace ColdStartV13.VisitGaussianPhysicalPrefixReplay
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGaussianPhysicalLabels
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitGaussianPhysicalReplayW ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeSolve (Valid)
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- Strict ancestors in storage order (latest edge is at the head).
Each appears in an earlier physicalWeight frontier. -/
def ancestors {p : ℕ} : List (Clock p)→List (List (Clock p))
  | [] => []
  | _::l => l::ancestors l

theorem ancestor_length {p : ℕ} {l a : List (Clock p)} (h : a∈ancestors l) : a.length<l.length := by
  induction l with
  | nil => simp [ancestors] at h
  | cons j l ih =>
    rw [ancestors,List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact (ih h).trans (by simp)

open Classical in
def prefixRead {p n j : ℕ} (w : Fin j→E) (path : List (Edge p)) : E :=
  match parse p path with
  | none => 0
  | some a =>
    let i := (levels p n).idxOf a
    if h : i<j then w ⟨i,h⟩ else 0

open Classical in
theorem prefix_ancestor {p n j : ℕ} {w : Fin j→E} {W : List (Edge p)→E}
    (hj : j<(levels p n).length)
    (hw : ∀ i : Fin j,w i=W (addr ((levels p n).get ⟨i.val,i.isLt.trans hj⟩)))
    (b : Node p) (hb : b∈levels p n) (hIndex : (levels p n).idxOf b=j)
    (a : List (Clock p)) (ha : a∈ancestors b.2) :
    prefixRead (n:=n) w (nodePath b.1 a)=W (nodePath b.1 a) := by
  have hl := ancestor_length ha
  have hB := (levels_mem b).mp hb
  let A : Node p:=(b.1,a)
  have ha' : A∈levels p n := (levels_mem A).mpr ⟨hB.1,hl.trans hB.2⟩
  have hi : (levels p n).idxOf A<j := (before A b ha' hb hl).trans_eq hIndex
  have hget : (levels p n).get ⟨(levels p n).idxOf A,hi.trans hj⟩=A :=
    List.idxOf_get (hi.trans hj)
  rw [prefixRead,parse_node]
  change (if h : (levels p n).idxOf A<j then w ⟨_,h⟩ else 0)=W (nodePath b.1 a)
  rw [dite_eq_left hi]
  exact (hw ⟨_,hi⟩).trans (congrArg (W ∘ addr) hget)

/-- The full exact center/table replay at an entering physical call
depends only on earlier labels and the original fixed cached G. -/
theorem replay_congr (C : Data d) (X Z : E) (W W' G : List (Edge C.p)→E)
    (i : Clock C.p) (l : List (Clock C.p))
    (h : ∀ a∈ancestors l,W (nodePath i a)=W' (nodePath i a)) :
    replay C X Z W G i l=replay C X Z W' G i l := by
  classical
  induction l with
  | nil => rfl
  | cons j l ih =>
    have he : W (nodePath i l)=W' (nodePath i l) := h l (by simp [ancestors])
    have hrec := ih (fun a ha=>h a (by simp [ancestors,ha]))
    let f (s : State C.p d) (w : E) : State C.p d :=
      if hv : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed then
        advance C s hv ⟨restore C s w,w,G (nodePath i l)⟩ j
      else s
    change f (replay C X Z W G i l) (W (nodePath i l)) =
      f (replay C X Z W' G i l) (W' (nodePath i l))
    exact congrArg₂ f hrec he

open Classical in
/-- No dependence on a future Gaussian packet enters the current
starting state, even though the auxiliary path may revisit an older
stored table. The statement is pointwise on the same tape. -/
theorem current (C : Data d) (B : ClockBank d) (noise : Noise C.p d) (X Z : E)
    (n j : ℕ) (hj : j<(levels C.p n).length) (b : Node C.p)
    (hb : b∈levels C.p n) (hIndex : (levels C.p n).idxOf b=j)
    (hvalid : b.2.length<C.k/2) (w : Fin j→E)
    (hw : ∀ i : Fin j,w i=(Wmap C B noise X Z) (addr ((levels C.p n).get ⟨i.val,i.isLt.trans hj⟩))) :
    replay C X Z (prefixRead (n:=n) w) (Gmap C noise) b.1 b.2=
      stateAt C B noise X Z b.1 b.2 := by
  refine (replay_congr C X Z _ _ _ _ _ ?_).trans (VisitGaussianPhysicalReplayW.actual C B (fun _=>0) noise X Z b.1 b.2 hvalid)
  intro a ha
  exact prefix_ancestor hj hw b hb hIndex a ha

end
end ColdStartV13.VisitGaussianPhysicalPrefixReplay
#print axioms ColdStartV13.VisitGaussianPhysicalPrefixReplay.current
