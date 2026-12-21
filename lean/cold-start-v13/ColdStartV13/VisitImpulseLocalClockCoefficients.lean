import ColdStartV13.VisitImpulseLocalLeadingClock

/-! Joint native unit-clock regularity starts with the original finite
terminal row coefficients. The exact thetaW endpoint cancels the two
equal horizontal reads, leaving an ordinary primitive of the position rate. -/
namespace ColdStartV13.VisitImpulseLocalClockCoefficients
open Set Finset MeasureTheory
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.LocalZeroGainBlock ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.QuadratureTail ColdStartV13.LocalResidualNodes
open private prim ones psize from ColdStartV13.VisitCoefficients
noncomputable section

theorem value_cont (n:ℕ) (j:Index n):Continuous (fun t=>value n t j) := by
  unfold value readRow datumWeight
  exact continuous_finsetSum _ (fun k _=>
    ((show Differentiable ℝ (mode k) from fun t=>(mode_hasDerivAt k t).differentiableAt).continuous).mul_const _)

theorem primitive_cont (n:ℕ) (j:Index n):Continuous (fun t=>prim n t j):=by
  unfold prim integ readRow datumWeight
  apply continuous_finsetSum _
  intro k _
  have hk:Differentiable ℝ (mode k):=fun t=>(mode_hasDerivAt k t).differentiableAt
  have hc:Continuous (fun t=>ones t*mode k t):=by simpa only [ones,one_mul] using hk.continuous
  have h:Differentiable ℝ (fun t=>moments ones t k):=by
    intro u
    exact (intervalIntegral.integral_hasDerivAt_right (a:=0) (hc.intervalIntegrable (0:ℝ) u)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).differentiableAt
  exact h.continuous.mul_const _

theorem position_value (p:ℕ) (r R L:ℝ) (j:Cube p):
    Continuous (fun t=>thetaW p r (1/2) R L t 1 (1/2) j):=by
  have he(t:ℝ):thetaW p r (1/2) R L t 1 (1/2) j=
      r*(-dRow p R 0 1 (1/2) j)-((1/2:ℝ)/(R^2/L))*zdRow p R t j:=by
    simp only [thetaW,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [he,zdRow,tensor]
  exact continuous_const.sub ((((primitive_cont _ _).mul_const _).mul_const _).const_mul _)

theorem position_rate (p:ℕ) (q L r:ℝ) (j:Cube p):
    Continuous (fun t=>wClockRate true p q L r t j):=by
  have he(t:ℝ):wClockRate true p q L r t j=
      -((1/2:ℝ)/((q^2)^2/L)) *
      tensor p (value ((2^p)^2) t) (integ (2^p) (gradeWeight p (q^2)) 1) (slopeMid (2^p)) j:=by
    simp [wClockRate,angleTimeStripe,neg_mul]
  simp_rw [he,tensor]
  exact (((value_cont _ _).mul_const _).mul_const _).const_mul _

end
end ColdStartV13.VisitImpulseLocalClockCoefficients
#print axioms ColdStartV13.VisitImpulseLocalClockCoefficients.primitive_cont
#print axioms ColdStartV13.VisitImpulseLocalClockCoefficients.position_value
#print axioms ColdStartV13.VisitImpulseLocalClockCoefficients.position_rate
