import ColdStartV13.VisitLocalOutputTableEnergy
import ColdStartV13.VisitCoefficientLocalBareBill

namespace ColdStartV13.VisitStackAuxiliaryCubeAtChart
open Set MeasureTheory Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientConcreteMatrices ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalBareFrozenPrice
open ColdStartV13.VisitLocalOutputTableEnergy ColdStartV13.VisitLocalMomentumTableEnergy
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitProjectionWeights ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The positive Hessian used by the literal signed correction is the
same cube at the moving coefficient's original earlier-centre chart. -/
theorem eq_cube (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (x : X)
    (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    tableEnergy (gibbs (scaledPotential C.U C.a)) C.frame hr hr₁ (center C.frame x i l y)
      (WithLp.toLp 2 (readBlock (VisitCoefficientEarlierCenters.noise j).castSucc y,readBlock (active j).castSucc y)) v =
      cube C hr hr₁ (chart C.frame r x i l j y) v := by
  obtain ⟨hz,hw,hg⟩:=VisitCoefficientNativeChartData.state C.frame r x i l j y
  have hα : r • projectBlock none (chart C.frame r x i l j y)=center C.frame x i l y := by
    rw [hz,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [cube,hα,hw,hg]
  rfl

theorem cube_le_charge (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    cube C hr.1 hr.2 (chart C.frame r x i.val l (nodeSlot C i a) y) v ≤
      localCharge C t u i a x y v := by
  intro l r hr
  rw [VisitCoefficientRetainedRows.cube_row C t u i a x y v,localCharge]
  exact le_add_of_nonneg_right (VisitCoefficientRetainedRows.nonneg C ht u x (VisitCoefficientSourceAddresses.output C i a) y v)
end
end ColdStartV13.VisitStackAuxiliaryCubeAtChart
#print axioms ColdStartV13.VisitStackAuxiliaryCubeAtChart.eq_cube
#print axioms ColdStartV13.VisitStackAuxiliaryCubeAtChart.cube_le_charge
