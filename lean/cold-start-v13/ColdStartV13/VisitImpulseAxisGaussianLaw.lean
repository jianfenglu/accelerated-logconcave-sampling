import ColdStartV13.VisitCoefficientZeroSkewOrbit
import ColdStartV13.VisitFreshScalarLaw
/-! Genuine canonical local W at endpoint, not a newly selected
transporter: use the existing strict theorem for any same-tape axis. -/
namespace ColdStartV13.VisitImpulseAxisGaussianLaw
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.GibbsCurvature
open ColdStartV13.VisitCoefficientCanonicalSkew ColdStartV13.VisitCoefficientConcreteMatrices
open ColdStartV13.GainSkewScalar ColdStartV13.GaussianObservation
open ColdStartV13.ObservationVelocity ColdStartV13.VisitShift
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

theorem axis_reader (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E):
    let b:=endpoint (C.q^2)
    let μ:=gibbs (scaledPotential C.U C.a)
    let T:=fun w=>flow C hr hr1 (x,w) b
    Measurable T ∧ Measure.map T (stdGaussian E)=
      (linearObservationJoint μ x r b (gainScale b)).fst:=by
  intro b μ T
  have hb:0<b:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (gain_range C).1
  have hb1:b<1:=(gain_range C).2
  exact VisitFreshScalarLaw.any_axis C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode
    hb hb1 (flow C hr hr1) (genuine C hr hr1) x b (right_mem_Icc.mpr hb.le)

theorem axis_actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E):
    let b:=endpoint (C.q^2)
    let μ:=gibbs (scaledPotential C.U C.a)
    Measure.map (fun w=>flow C hr hr1 (x,w) b) (stdGaussian E)=
      (linearObservationJoint μ x r b (gainScale b)).fst:=(axis_reader C hr hr1 x).2
end
end ColdStartV13.VisitImpulseAxisGaussianLaw
#print axioms ColdStartV13.VisitImpulseAxisGaussianLaw.axis_reader
#print axioms ColdStartV13.VisitImpulseAxisGaussianLaw.axis_actual

