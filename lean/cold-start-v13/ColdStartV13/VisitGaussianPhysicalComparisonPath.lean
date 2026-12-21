import ColdStartV13.VisitGaussianPhysicalFitJoin
import ColdStartV13.VisitGaussianOffTreeCompareRoot
import ColdStartV13.VisitGaussianOffTreeCompareCenter
import ColdStartV13.VisitGaussianOffTreeLive
import ColdStartV13.ComparisonTableRead

namespace ColdStartV13.VisitGaussianPhysicalComparisonPath
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareCenter
open ColdStartV13.VisitGaussianOffTreeCompareRoot ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame
open Finset WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- The physical node witness relates the native comparison run to
the existing comparison tree at the same labels. W is the normalized
same-tape shift and G is the original cached physical-array input;
neither is a new stand-in value used only for the leaf comparison. -/
structure At (C : Data d) (X Z : E) (W G : List (Edge C.p)→E)
    (i : Clock C.p) (path : List (Clock C.p)) (s : State C.p d) : Prop where
  task : s.cfg.task=.physical
  label : s.cfg.path=nodePath i path
  radius : s.cfg.row.radius=radius C.q i path
  center : center s=C.frame.physicalCenter X Z W G i path

theorem root (C : Data d) (X Z : E) (W G : List (Edge C.p)→E) (i : Clock C.p) :
    At C X Z W G i [] (initial C .physical X Z i) := by
  refine ⟨rfl,rfl,?_,VisitGaussianOffTreeCompareRoot.center_eq C .physical X Z i⟩
  simp [initial,initialCfg,initialStored,radius,rootRadius]

private theorem geometric_fit (C : Data d) {r R δ : ℝ} (hv : Valid C r R δ)
    (hR : R=C.q^2) (hδ : δ=1/2) (x : E) (z : E×E) :
    fit C hv x z=C.frame.localSolve r (radius_pos C hv) hv.radius_hi x z.1 z.2 := by
  subst R
  subst δ
  exact VisitGaussianPhysicalFitJoin.fitted_eq C hv x z

private theorem solve_radius_congr (C : Data d) {r r' : ℝ} (e : r=r')
    (h₀ : 0<r) (h₁ : r≤1) (h₀' : 0<r') (h₁' : r'≤1) (x W G : E) :
    C.frame.localSolve r h₀ h₁ x W G=C.frame.localSolve r' h₀' h₁' x W G := by
  subst r'
  rfl

/-- Actual output of the native comparison visit agrees node-for-node
with the preexisting physicalCenter recursion. The only two input
equalities are the same label's realized W and the cached G. -/
theorem output (C : Data d) (X Z : E) (W G : List (Edge C.p)→E)
    {i : Clock C.p} {path : List (Clock C.p)} {s : State C.p d}
    {b k : ℕ} (hLive : Ready C b (k+1) s.cfg)
    (A : At C X Z W G i path s) (S G₀ : E)
    (hw : W s.cfg.path=normalizedW C s S) (hg : G s.cfg.path=G₀)
    (j : Clock C.p) :
    let h := VisitGaussianOffTreeLive.valid C hLive
    let z := (normalizedW C s S,G₀)
    let T := gridRows C.q C.L s.cfg (fun t=>S t) (fun t=>G₀ t)
    let Q := forceFit C h (center s) z
    At C X Z W G i (j::path) (VisitGaussianOffTreeCompareVisit.output s T Q j) := by
  intro h z T Q
  have htask : s.cfg.task≠.auxiliary := by rw [A.task];decide
  have hδ := VisitGaussianPhysicalFitJoin.main_speed C hLive.1 htask
  have hR := VisitGaussianPhysicalFitJoin.main_ratio C hLive.1 htask
  have hGood := (VisitGaussianOffTreeLive.shapes C hLive.1).1
  refine ⟨A.task,?_,?_,?_⟩
  · change Edge.output j.val::s.cfg.path=Edge.output j.val::nodePath i path
    rw [A.label]
  · change s.cfg.row.radius *
      scale C.p (VisitScales.R C.q (s.cfg.row.radius*s.cfg.row.speed)) C.L (outIndex j)=_
    rw [hR,A.radius]
    exact radius_output C.frame.q_pos C.frame.q_ceil C.p1 i j path
  · rw [show center (VisitGaussianOffTreeCompareVisit.output s T Q j)=
      fit C h (center s) z (outIndex j) from output_eq C s hGood h S G₀ j]
    rw [geometric_fit C h hR hδ]
    rw [(C.frame.physicalCenter_child C.p1 X Z W G i j path).1]
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i path
    refine (congrFun (solve_radius_congr C A.radius (radius_pos C h) h.radius_hi
      hr.1 hr.2 (center s) z.1 z.2) (outIndex j)).trans ?_
    have hw' : z.1=W (nodePath i path) := by
      rw [←A.label]
      exact hw.symm
    have hg' : z.2=G (nodePath i path) := by
      rw [←A.label]
      exact hg.symm
    rw [A.center,hw',hg']

/-- A terminal comparison return is the published comparison physical
force at the very same leaf. No terminal W or fresh side variable is
required to identify it. -/
theorem leaf (C : Data d) (B : ClockBank d) (n : Noise C.p d)
    (X Z : E) (W G : List (Edge C.p)→E) {i : Clock C.p}
    {path : List (Clock C.p)} {s : State C.p d}
    (A : At C X Z W G i path s) :
    (visit C B n 0 s).ret=C.frame.physicalForce X Z W G i path := by
  have hd : s.cfg.task≠.decode := by rw [A.task];decide
  simp only [VisitGaussianOffTreeCompareVisit.visit,hd,ite_false,physicalForce,A.center,A.radius]
end
end ColdStartV13.VisitGaussianPhysicalComparisonPath
#print axioms ColdStartV13.VisitGaussianPhysicalComparisonPath.output
#print axioms ColdStartV13.VisitGaussianPhysicalComparisonPath.leaf
