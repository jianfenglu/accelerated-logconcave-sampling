import ColdStartV13.VisitImpulseNativeRootAvLog
import ColdStartV13.VisitImpulseNativeRootStaticGauge
import ColdStartV13.VisitImpulseNativeRootReadLaw

namespace ColdStartV13.VisitImpulseNativeRootScalar
open MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitImpulseNativeRootAvLog ColdStartV13.VisitImpulseNativeRootReadLaw
open ColdStartV13.VisitImpulseInitialBlockRN ColdStartV13.InitialBlockCoordinates
open ColdStartV13.FisherHeatPointwise ColdStartV13.VisitImpulseNativeStaticRootPack
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitComplementDensity
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def test (C : Data d) (z : X×X) : ℝ :=
  row C (z.1,(root C) z.2)

theorem measurable (C : Data d) : Measurable (test C) :=
  (row_meas C).comp (measurable_fst.prodMk ((root C).continuous.measurable.comp measurable_snd))

theorem root_read {n : ℕ} (i : Fin n) (y : ArraySpace n d) :
    (lift (d:=d) (basis i)).adjoint y=readBlock i y := by
  ext j
  rw [basis_adjoint,readBlock_apply]

theorem identify (C : Data d) (z : X×X) :
    test C z=defect C.frame z.1 z.2+
      (logDensity (ref C) 1 z.1-logDensity (ref C) (1-(1/2:ℝ)^2)
        (z.1+(1/2:ℝ) • initialBlock C.frame z)) := by
  have hJ : (root C).adjoint.comp (root C)=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (Total C.p C.H+1)))
  have he : (root C).adjoint ((root C) z.2)=z.2 := DFunLike.congr_fun hJ z.2
  unfold test row rootDefect
  rw [he]

/-- Exact scalar gauge on any genuine original padded read dimension. -/
theorem padded (C : Data d) {n : ℕ} (y : State d (n+1)) :
    let J := lift (d:=d) (basis (0:Fin (n+1)))
    j (ref C) J (chartT C.frame C.p1 J) (1/2) y=
      test C (VisitImpulseNativeRootReadLaw.read 0 y) := by
  intro J
  have hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (n+1)))
  have h := VisitImpulseNativeRootStaticGauge.actual C J hJ y
  have he : J.adjoint y.2=readBlock (0:Fin (n+1)) y.2 := root_read 0 y.2
  rw [identify]
  simp only [ref,VisitImpulseNativeRootReadLaw.read] at *
  rw [h,he]
  rfl

end
end ColdStartV13.VisitImpulseNativeRootScalar
#print axioms ColdStartV13.VisitImpulseNativeRootScalar.padded
