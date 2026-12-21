import ColdStartV13.VisitGainTimeInitialWindowCurvature
import ColdStartV13.VisitInitialPhysicalCotangent

/-! The continuous root score used on the shared tape is literally the
initial address of the original physical table: the same finite word,
radius and sigmoid-free fitted B_t evaluated at the retained root. -/
namespace ColdStartV13.VisitGainTimeInitialTableGeometry
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledPathWords
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitInitialEntropyJointSource (root)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitGainTimeInitialDirectBorel (centre TestParam)
open ColdStartV13.VisitInitialEntropyJointTest (clipClock clipClock_eq)
open scoped RealInnerProductSpace
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

theorem radius (C : Data d) (t : ℝ) (u : C.ClockChoice) :
    pathRadius (C.w t u none).d=Real.sqrt (1-t^2) := by
  change Real.sqrt (1-∑ _i : Fin 1,t^2)=_
  simp

theorem address (C : Data d) (t : ℝ) (u : C.ClockChoice)
    (x : X) (y : Retained C.p C.H d) :
    pathRead x (C.w t u none).d (C.obs t u none x) y =
      x+t • root C (t,(x,readBlock 0 y)) := by
  let R := reads C.p C.H d
  let z := readBlock (0 : Fin (Total C.p C.H)) y
  change x+∑ _i : Fin 1,t • initialB C.frame R (2*t) (x,y) = x+t • root C (t,(x,z))
  calc
    _ = x+t • initialB C.frame R (2*t) (x,y) := by rw [Fin.sum_univ_one]
    _ = x+t • B C.frame t x z := rfl
    _ = _ := rfl

theorem retained (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (s : ℝ) (x z : X) (y : ArraySpace (Total C.p C.H+1) d) :
    pathRead x (C.w t u none).d (C.obs t u none x) (keep y) =
      centre C (VisitGainTimeInitialDirectBorel.clipped
        ((t,((s,x),(readBlock ((0:Fin (Total C.p C.H)).castSucc) y,z))) : TestParam d)) := by
  have hz : readBlock (0:Fin (Total C.p C.H)) (keep y)=
      readBlock ((0:Fin (Total C.p C.H)).castSucc) y := by ext i; rfl
  rw [address,hz]
  change _ =
    x+clipClock t • root C (clipClock t,(x,readBlock ((0:Fin (Total C.p C.H)).castSucc) y))
  rw [clipClock_eq ht]

#print axioms radius
#print axioms address
#print axioms retained
end
end ColdStartV13.VisitGainTimeInitialTableGeometry
