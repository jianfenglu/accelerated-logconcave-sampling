import ColdStartV13.VisitImpulseLocalEntropyInputBridge

/-! Pull a fixed native entropy covector through the original signed clock integral. -/
namespace ColdStartV13.VisitImpulseLocalEntropyInputBridge
open Set MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeDeltaFibre
open ColdStartV13.VisitFreshFittedClock
open ColdStartV13.VisitTerminalCharts
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem interval_pair {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (q:Y→L[ℝ] ℝ) (F:ℝ→Y) (P:ℝ→ℝ) (hF:Continuous F)
    (hP:∀t∈Icc (0:ℝ) 1,P t=q (F t)):
    (∫t in (0:ℝ)..1,P t)=q (∫t in (0:ℝ)..1,F t):=by
  rw [←q.intervalIntegral_comp_comm (hF.intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro t ht
  exact hP t ((uIcc_of_le (by norm_num:(0:ℝ)≤1)) ▸ ht)

set_option maxHeartbeats 200000 in
theorem pointwise_time (C:Data d) (μ:Measure E) (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p:ℝ) (y:Tape C)
    (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
    let l:=List.ofFn a.2
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let X:=center C.frame x i.val l y
    let W:=VisitImpulseFullArrayPair.pair (d:=d) j y
    let S:=(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
    let J:=velocity C X hr.1 hr.2 W-skewScore C hr.1 hr.2 X W S
    payoff C μ x i a ζ s p t y=inner ℝ S (delta C hr.1 hr.2 X true t W J):=by
  intro l hr j β e X W S J
  let u:C.ClockChoice:=clockChoice C t
  have htime:(u i a:ℝ)=t:=clip_eq ht
  have hEq:=pointwise C u μ x i a ζ s p y
  change payoff C μ x i a ζ s p t y=inner ℝ S (delta C hr.1 hr.2 X true (u i a) W J) at hEq
  rw [htime] at hEq
  exact hEq

end
end ColdStartV13.VisitImpulseLocalEntropyInputBridge
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputBridge.interval_pair
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputBridge.pointwise_time
