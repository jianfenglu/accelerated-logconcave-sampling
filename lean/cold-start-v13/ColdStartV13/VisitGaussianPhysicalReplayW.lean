import ColdStartV13.VisitGaussianNativeShiftRestore
import ColdStartV13.VisitGaussianPhysicalBranch

namespace ColdStartV13.VisitGaussianPhysicalReplayW
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareRoot
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame
open WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

open Classical in
/-- Replay physical creator states using only ancestral W-mark reads
and the frozen physical G cache. The current mark is never read to
construct the current entering state. -/
def replay (C : Data d) (X Z : E) (W G : List (Edge C.p)→E)
    (i : Clock C.p) : List (Clock C.p)→State C.p d
  | [] => initial C .physical X Z i
  | j::l =>
    let s := replay C X Z W G i l
    let w := W (nodePath i l)
    let g := G (nodePath i l)
    if h : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed then
      advance C s h ⟨restore C s w,w,g⟩ j
    else s

/-- This replay is pointwise the native comparison state using the
same elementary tape; it is not an equality merely in distribution. -/
theorem actual (C : Data d) (B : ClockBank d) (grad : Vec d→Vec d)
    (n : Noise C.p d) (X Z : E) (i : Clock C.p) (l : List (Clock C.p))
    (h : l.length<C.k/2) :
    replay C X Z (Wmap C B n X Z) (Gmap C n) i l=stateAt C B n X Z i l := by
  classical
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hl : l.length<C.k/2 := by simp only [List.length_cons] at h;omega
    let s := stateAt C B n X Z i l
    let k := C.k/2-(l.length+2)
    let v := step C B n k s
    have M := matched C B grad n X Z i l hl
    have hv : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed :=
      valid C M.1
    have hW : Wmap C B n X Z (nodePath i l)=v.W := Wmap_node C B n X Z i l
    have hP : s.cfg.path=nodePath i l := M.2.2.1.label
    have hT : s.cfg.task=.physical := M.2.2.1.task
    have hG : Gmap C n (nodePath i l)=v.G := by
      rw [←hP]
      change toLp 2 (n s.cfg.path .physical)=toLp 2 (readGain n s.cfg)
      simp only [readGain,hT,ite_true]
    have hS : restore C s v.W=v.S := restore_normalized C s hv v.S
    have hStep : (⟨restore C s (Wmap C B n X Z (nodePath i l)),
        Wmap C B n X Z (nodePath i l),Gmap C n (nodePath i l)⟩ : Step d)=v := by
      rw [hW,hG,hS]
    rw [replay,ih hl,stateAt]
    change (if hq : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed then
      advance C s hq ⟨restore C s (Wmap C B n X Z (nodePath i l)),
        Wmap C B n X Z (nodePath i l),Gmap C n (nodePath i l)⟩ j else s) =
      (if hq : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed then advance C s hq v j else s)
    rw [dite_eq_left hv,hStep]
    rw [dite_eq_left hv]
end
end ColdStartV13.VisitGaussianPhysicalReplayW
#print axioms ColdStartV13.VisitGaussianPhysicalReplayW.actual
