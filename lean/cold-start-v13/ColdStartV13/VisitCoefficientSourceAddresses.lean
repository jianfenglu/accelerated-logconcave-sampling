import ColdStartV13.VisitCoefficientScheduledBank
import ColdStartV13.VisitCoefficientFreshPhysicalCenter
/-! Exact Hessian address/radius readback for entering, comparison-grid,
local-clock output, interior initial and endpoint observations. -/
namespace ColdStartV13.VisitCoefficientSourceAddresses
open Set Real MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame ColdStartV13.VisitShift
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledPathWords ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.Quadrature ColdStartV13.VisitCoefficients ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.ForceMixing
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def prefixAddr (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) : C.Idx := some (some (i,some (a,none)))
def output (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) : C.Idx := some (some (i,some (a,some none)))
def grid (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) (k : Cube C.p) : C.Idx := some (some (i,some (a,some (some k))))
def root (C : Data d) (i : Root C.p) : C.Idx := some (some (i,none))

theorem native_read (C : Data d) (t : ℝ) (u : C.ClockChoice) (j : C.Idx) (x : X) (y : C.Y) :
    pathRead x (C.w t u j).d (C.obs t u j x) y = read C.frame (reads C.p C.H d) (C.w t u j) (x,y) := rfl

theorem prefix_at (C : Data d) (t : ℝ) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (x : X) (y : C.Y) :
    let j := prefixAddr C i a
    let l := List.ofFn a.2
    pathRadius (C.w t u j).d=radius C.q i.val l ∧
    pathRead x (C.w t u j).d (C.obs t u j x) y=(inputs C.frame (reads C.p C.H d) i.val l (x,y)).1 := by
  intro j l
  let W := prefixWord (Y:=C.Y) (E:=X) C.q i.val l
  have hR := prefix_rem (Y:=C.Y) (E:=X) C.frame.q_ceil i.val l
  have hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  constructor
  · change √(rem W)=_
    rw [show rem W=(radius C.q i.val l)^2 from hR,sqrt_sq hr.1.le]
  · exact prefix_read C.frame (reads C.p C.H d) C.p1 i.val l (x,y)

theorem grid_at (C : Data d) (t : ℝ) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (k : Cube C.p)
    (x : X) (y : C.Y) :
    let j := grid C i a k
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let z := inputs C.frame (reads C.p C.H d) i.val l (x,y)
    pathRadius (C.w t u j).d=r*scale C.p (C.q^2) C.L k ∧
    pathRead x (C.w t u j).d (C.obs t u j x) y=C.frame.localSolve r hr.1 hr.2 z.1 z.2.1 z.2.2 k := by
  intro j l r hr z
  let W := prefixWord (Y:=C.Y) (E:=X) C.q i.val l
  have hR := cube_rem C.frame W i.val l k (prefix_rem C.frame.q_ceil i.val l)
  constructor
  · change √(rem (addCube (q:=C.q) (L:=C.L) W i.val l k))=_
    rw [hR,sqrt_sq (mul_nonneg hr.1.le (scale_bounds (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor k).1.le)]
  · exact cube_read C.frame (reads C.p C.H d) C.p1 i.val l k (x,y)

theorem output_at (C : Data d) (t : ℝ) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (x : X) (y : C.Y) :
    let j := output C i a
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let z := inputs C.frame (reads C.p C.H d) i.val l (x,y)
    pathRadius (C.w t u j).d=r*C.q^2 ∧
    pathRead x (C.w t u j).d (C.obs t u j x) y=z.1+(r*endpoint (C.q^2)) •
      render C.frame (reads C.p C.H d) (.localW i.val l (u i a) 1 (1/2)) (x,y) := by
  intro j l r z
  let W := prefixWord (Y:=C.Y) (E:=X) C.q i.val l
  have hR := output_rem W i.val l (u i a) C.frame.q_ceil (prefix_rem C.frame.q_ceil i.val l)
  constructor
  · change √(rem (addOutput (q:=C.q) W i.val l (u i a)))=_
    rw [hR,sqrt_sq (mul_nonneg (radius_bounds C.frame.q_pos C.frame.q_ceil i.val l).1.le (sq_nonneg _))]
  · change read C.frame _ (more W _ _) (x,y)=_
    rw [more_read,prefix_read C.frame (reads C.p C.H d) C.p1]

theorem root_at (C : Data d) (t : ℝ) (u : C.ClockChoice) (i : Root C.p) (x : X) (y : C.Y) :
    let j := root C i
    pathRadius (C.w t u j).d=rootRadius C.p i.val ∧
    pathRead x (C.w t u j).d (C.obs t u j x) y=C.frame.rootSolve x ((reads C.p C.H d).Z y) i.val := by
  intro j
  constructor
  · change √(rem (rootWord (Y:=C.Y) (E:=X) i.val))=_
    rw [root_rem,sqrt_sq (rootRadius_bounds C.p i.val).1.le]
  · change read C.frame (reads C.p C.H d) (one _ _) (x,y)=_
    rw [one_read]
    exact initial_at_node C.frame (reads C.p C.H d) (x,y) i.val
end
end ColdStartV13.VisitCoefficientSourceAddresses
#print axioms ColdStartV13.VisitCoefficientSourceAddresses.grid_at
#print axioms ColdStartV13.VisitCoefficientSourceAddresses.output_at
