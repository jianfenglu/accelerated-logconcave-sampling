import ColdStartV13.VisitImpulseNativeRootStaticGauge
import ColdStartV13.VisitImpulseRootQuadraticLog

namespace ColdStartV13.VisitEdropInitialCompactLog
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitImpulseInitialBlockRN ColdStartV13.InitialBlockCoordinates
open ColdStartV13.VisitImpulseInitialAmbientRN ColdStartV13.VisitImpulseScheduledFibrePrice
open ColdStartV13.GibbsCurvature ColdStartV13.FisherHeatPointwise ColdStartV13.HeatTail
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def ref (C : Data d) : Measure X := gibbs (scaledPotential C.U C.a)

instance ref_probability (C : Data d) : IsProbabilityMeasure (ref C) :=
  gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))

/-- Genuine compact scalar of the original initial physical entropy
clock; all spectator Gaussian coordinates cancel exactly. -/
def row (C : Data d) (z : X×X) : ℝ :=
  defect C.frame z.1 z.2+(logDensity (ref C) 1 z.1-
    logDensity (ref C) (1-(1/2:ℝ)^2) (z.1+(1/2:ℝ) • initialBlock C.frame z))

theorem row_measurable (C : Data d) : Measurable (row C) := by
  let P := ref C
  have hA : 90≤C.A := by have := C.hA; omega
  have hForce := (scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl
    C.hU C.hsc C.hlip C.x₀ C.hmode).2.1
  have hF (r : ℝ) (hr : 0<r) (_ : r≤1) : ContDiff ℝ 1 (C.frame.force r) := hForce r hr
  have hB : Continuous (initialBlock C.frame) :=
    (initialBlock_contDiff C.frame hF one_ne_zero).continuous
  have hZ : Continuous (fun z : X×X=>z.1+(1/2:ℝ) • initialBlock C.frame z) :=
    continuous_fst.add (hB.const_smul (1/2:ℝ))
  exact (defect_joint_measurable C.frame hF).add
    (((logDensity_contDiff P (by norm_num : (0:ℝ)<1) 1).continuous.measurable.comp measurable_fst).sub
      ((logDensity_contDiff P (by norm_num : (0:ℝ)<1-(1/2:ℝ)^2) 1).continuous.measurable.comp hZ.measurable))

theorem row_integrable (C : Data d) (μ : Measure (X×X)) [IsFiniteMeasure μ]
    (hμ : Integrable (fun z : X×X=>(1+‖z‖)^2) μ) : Integrable (row C) μ := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hF (r : ℝ) (hr : 0<r) (_ : r≤1) : ContDiff ℝ 1 (C.frame.force r) :=
    (scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl
      C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 r hr
  have hSmall := root_small hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode
  exact VisitImpulseRootQuadraticLog.initial_sheared_raw hμ C.frame C.p1 hSmall hF (ref C)
    (c:=1/2) (by norm_num) id ⟨1,LipschitzWith.id⟩

theorem raw_eq (C : Data d) {n : ℕ} (y : State d (n+1)) :
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    j (ref C) R (chartT C.frame C.p1 R) (1/2) y=row C (y.1,readBlock 0 y.2) := by
  intro R
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (n+1)))
  have h := VisitImpulseNativeRootStaticGauge.actual C R hR y
  have he : R.adjoint y.2=readBlock (0:Fin (n+1)) y.2 := by
    ext i
    change (lift (basis (0:Fin (n+1)))).adjoint y.2 i=(readBlock (0:Fin (n+1)) y.2) i
    rw [basis_adjoint,readBlock_apply]
  simpa only [ref,row,defect,he] using h

end
end ColdStartV13.VisitEdropInitialCompactLog
#print axioms ColdStartV13.VisitEdropInitialCompactLog.row_measurable
#print axioms ColdStartV13.VisitEdropInitialCompactLog.row_integrable
#print axioms ColdStartV13.VisitEdropInitialCompactLog.raw_eq
