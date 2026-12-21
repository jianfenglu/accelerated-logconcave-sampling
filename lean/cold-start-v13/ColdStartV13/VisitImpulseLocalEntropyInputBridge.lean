import ColdStartV13.VisitImpulseLocalSignedObservables
import ColdStartV13.VisitImpulseLocalLeadingClock
import ColdStartV13.VisitImpulseLocalSkewTest
import ColdStartV13.VisitImpulseNativeTypedCovector
import ColdStartV13.VisitImpulseNativeDeltaFibre
import ColdStartV13.VisitImpulseNativeDeltaEnergy

/-! The exact momentum input term of the original entropy clock is the
same common Δ_G as in the separately priced local signed test. The source
measure and retained score are the original finite-p ones. -/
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

theorem common_clock (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E):
    clock true false C.frame hr hr1 x=clockRow C hr hr1 x true:=rfl

set_option maxHeartbeats 350000 in
theorem pointwise (C:Data d) (u:C.ClockChoice) (μ:Measure E) (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p:ℝ) (y:Tape C):
    let l:=List.ofFn a.2
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let X:=center C.frame x i.val l y
    let W:=VisitImpulseFullArrayPair.pair (d:=d) j y
    let S:=(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
    let J:=velocity C X hr.1 hr.2 W-skewScore C hr.1 hr.2 X W S
    input C μ ζ s p j y (WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C u μ x i a false ζ s p y))=
      inner ℝ S (delta C hr.1 hr.2 X true (u i a) W J) :=by
  intro l hr j β e X W S J
  have hP:input C μ ζ s p j y=(innerSL ℝ S).comp (ContinuousLinearMap.snd ℝ E E):=
    retained_pA μ β ζ j s y
  rw [hP]
  change inner ℝ S (VisitImpulseNativeDeltaEnergy.portDelta C u μ x i a false ζ s p y true)=_
  apply congrArg (inner ℝ S)
  let A:=clock true false C.frame hr.1 hr.2 X
  let G:=clockRow C hr.1 hr.2 X true
  let t:ℝ:=u i a
  let V:=velocity C X hr.1 hr.2 W
  let K:=skewScore C hr.1 hr.2 X W S
  have hAG:A=G:=common_clock C hr.1 hr.2 X
  change deriv (fun v=>A v W) t-fderiv ℝ (A t) W V+
    fderiv ℝ (A t) W K = deriv (fun v=>G v W) t-fderiv ℝ (G t) W (V-K)
  rw [hAG,map_sub]
  abel


end
end ColdStartV13.VisitImpulseLocalEntropyInputBridge
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputBridge.common_clock
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputBridge.pointwise
