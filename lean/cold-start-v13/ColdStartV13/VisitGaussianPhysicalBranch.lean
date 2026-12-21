import ColdStartV13.VisitGaussianNativeGainRead
import ColdStartV13.VisitGaussianNativeComparisonStep
import ColdStartV13.VisitGaussianPhysicalComparisonPath
import ColdStartV13.VisitGaussianOffTreeStoredForces

namespace ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeCompareRoot ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeStoredForces ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitGaussianPhysicalComparisonPath
open WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

open Classical in
/-- The physical comparison state at the exact typed output path.
Each reference subtree is the same already defined deterministic
comparator on the same elementary input tape. The invalid default is
excluded on every actual scheduled path below. -/
def stateAt (C : Data d) (B : ClockBank d) (n : Noise C.p d)
    (X Z : E) (i : Clock C.p) : List (Clock C.p)→State C.p d
  | [] => initial C .physical X Z i
  | j::path =>
    let s := stateAt C B n X Z i path
    let k := C.k/2-(path.length+2)
    if hv : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed then
      advance C s hv (step C B n k s) j
    else s

/-- Actual native executable state at the same typed physical path.
Its generated table uses the original executable auxiliary returns,
not the coupled comparison returns. -/
def execAt (C : Data d) (grad : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (i : Clock C.p) : List (Clock C.p)→Config C.p d
  | [] => initialCfg .physical (fun j=>X j) (fun j=>Z j) i
  | j::path =>
    let cfg := execAt C grad n X Z i path
    outputCfg cfg (generatedTable C.q C.L grad n (C.k/2-(path.length+2)) cfg) j

def mark (C : Data d) (B : ClockBank d) (n : Noise C.p d)
    (X Z : E) (i : Clock C.p) (path : List (Clock C.p)) : E :=
  (step C B n (C.k/2-(path.length+2)) (stateAt C B n X Z i path)).W

/-- Parsing only the actual physical nodePath encoding. Auxiliary
reference paths do not become physical marks. -/
def parse (p : ℕ) : List (Edge p) → Option (Clock p × List (Clock p))
  | [.root i] => if h : i<(2^p)^2+1 then some (⟨i,h⟩,[]) else none
  | .output j::path =>
    if h : j<(2^p)^2+1 then (parse p path).map (fun s=>(s.1,⟨j,h⟩::s.2))
    else none
  | _ => none

theorem parse_node {p : ℕ} (i : Clock p) (l : List (Clock p)) :
    parse p (nodePath i l)=some (i,l) := by
  induction l with
  | nil => simp [parse,nodePath,i.isLt]
  | cons j l ih => simp [parse,nodePath,j.isLt,ih]

def Wmap (C : Data d) (B : ClockBank d) (n : Noise C.p d) (X Z : E)
    (path : List (Edge C.p)) : E :=
  (parse C.p path).elim 0 (fun i=>mark C B n X Z i.1 i.2)

theorem Wmap_node (C : Data d) (B : ClockBank d) (n : Noise C.p d)
    (X Z : E) (i : Clock C.p) (l : List (Clock C.p)) :
    Wmap C B n X Z (nodePath i l)=mark C B n X Z i l := by
  simp only [Wmap,parse_node,Option.elim_some]

set_option maxHeartbeats 360000 in
/-- All valid typed physical states share the actual comparison chart
and the exact executed request layout at the same native address. -/
theorem matched (C : Data d) (B : ClockBank d) (grad : Vec d→Vec d)
    (n : Noise C.p d) (X Z : E) (i : Clock C.p) (path : List (Clock C.p))
    (hl : path.length<C.k/2) :
    let s := stateAt C B n X Z i path
    let e := execAt C grad n X Z i path
    Ready C path.length (C.k/2-(path.length+1)) s.cfg ∧
      Consistent C s ∧
      At C X Z (Wmap C B n X Z) (Gmap C n) i path s ∧
      layout e=layout s.cfg := by
  classical
  induction path with
  | nil =>
    exact ⟨VisitGaussianOffTreeLive.root C .physical _ _ i,VisitGaussianOffTreeStoredForces.root C .physical X Z i,
      VisitGaussianPhysicalComparisonPath.root C X Z _ _ i,rfl⟩
  | cons j l ih =>
    let s := stateAt C B n X Z i l
    let e := execAt C grad n X Z i l
    let k := C.k/2-(l.length+2)
    have hl' : l.length<C.k/2 := by simp only [List.length_cons] at hl;omega
    obtain ⟨hLive,hCons,hAt,hLayout⟩:=ih hl'
    have he : C.k/2-(l.length+1)=k+1 := by
      dsimp only [k]
      simp only [List.length_cons] at hl
      omega
    rw [he] at hLive
    have hv : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed :=
      VisitGaussianOffTreeLive.valid C hLive
    let v := step C B n k s
    let next := advance C s hv v j
    have hn : stateAt C B n X Z i (j::l)=next := by
      change (if hv : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed then
        advance C s hv v j else s)=next
      exact dite_eq_left hv
    rw [hn]
    have hPath : s.cfg.path=nodePath i l := hAt.label
    have hTask : s.cfg.task=.physical := hAt.task
    have hW : Wmap C B n X Z s.cfg.path=normalizedW C s v.S := by
      change Wmap C B n X Z s.cfg.path=mark C B n X Z i l
      rw [hPath,Wmap_node]
    have hG : Gmap C n s.cfg.path=v.G := by
      change toLp 2 (n s.cfg.path .physical)=toLp 2 (readGain n s.cfg)
      simp only [readGain,hTask,ite_true]
    refine ⟨?_,?_,VisitGaussianPhysicalComparisonPath.output C X Z _ _ hLive hAt v.S v.G hW hG j,?_⟩
    · exact VisitGaussianOffTreeLive.output C hLive _ _ j
    · exact VisitGaussianOffTreeStoredForces.output C s (shapes C hLive.1).1 hCons hv v.S v.G j
    · obtain ⟨P,Q,hP⟩:∃ P Q,generatedTable C.q C.L grad n k e=gridRows C.q C.L e P Q := by
        unfold generatedTable
        exact ⟨_,_,rfl⟩
      change layout (outputCfg e (generatedTable C.q C.L grad n k e) j)=layout next.cfg
      rw [hP]
      exact VisitGaussianOffTreeLayout.output C.q C.L hLayout P Q (fun i=>v.S i) (fun i=>v.G i) j

/-- Leaves in the literal physical frontier have their same executed
and comparison native addresses; the comparison return matches the
published physicalForce evaluator on all these W marks and cached G. -/
theorem terminal (C : Data d) (B : ClockBank d) (grad : Vec d→Vec d)
    (n : Noise C.p d) (X Z : E) (i : Clock C.p) (l : List (Clock C.p)) (hl : l.length<C.k/2) :
    let s := stateAt C B n X Z i l
    let e := execAt C grad n X Z i l
    let q := C.frame.physicalForce X Z (Wmap C B n X Z) (Gmap C n) i l
    e.path=nodePath i l ∧
      (visit C B n 0 s).ret=q :=
  let M := matched C B grad n X Z i l hl
  ⟨(congrArg Layout.path M.2.2.2).trans M.2.2.1.label,
    VisitGaussianPhysicalComparisonPath.leaf C B n X Z _ _ M.2.2.1⟩
end
end ColdStartV13.VisitGaussianPhysicalBranch
#print axioms ColdStartV13.VisitGaussianPhysicalBranch.matched
#print axioms ColdStartV13.VisitGaussianPhysicalBranch.terminal
