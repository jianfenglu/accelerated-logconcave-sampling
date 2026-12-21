import ColdStartV13.VisitImpulseLocalClockRawSlice
import ColdStartV13.VisitImpulseLocalClockSignedRuleBase
import ColdStartV13.VisitImpulseLocalPhysicalLeading
import ColdStartV13.VisitImpulseLocalClockIntegrandForm

/-! Pointwise scalarization of the exact physical local quadrature.
The open clock term contains the actual W endpoint defect; the
original full corrected score current is used in every prefix. -/
namespace ColdStartV13.VisitImpulseLocalClockSignedRule
open Set Finset MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.Quadrature ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.QuadratureError
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.VisitImpulseLocalGPolynomial ColdStartV13.VisitImpulseLocalClockOriginDefect
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulseLocalClockIntegrandForm
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem pointwise (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (w:Z) (S:E):
    let J:=velocity C x hr hr1 w-skewScore C hr hr1 x w S
    let F:=fun t=>inner ℝ S (raw C hr hr1 x t w J)
    inner ℝ S (∫t in (0:ℝ)..1,delta C hr hr1 x true t w J)=
      ∑j:Clock C.p,clenshawCurtis (gridN C.p) j *
        (inner ℝ S (defect C hr hr1 x w.1)+
          ∫t in Ioc (0:ℝ) (node ((2^C.p)^2) j),F t) :=by
  intro J F
  let L:E→L[ℝ]ℝ:=innerSL ℝ S
  let B:=fun t=>raw C hr hr1 x t w J
  have hB:Continuous B:=rawSliceCont C hr hr1 x w J
  have hR:(∫t in (0:ℝ)..1,delta C hr hr1 x true t w J)=
      localRule C.p (fun u=>defect C hr hr1 x w.1+∫t in (0:ℝ)..u,B t):=vector_rule C hr hr1 x w S
  have h₁:L (∫t in (0:ℝ)..1,delta C hr hr1 x true t w J)=
      L (localRule C.p (fun u=>defect C hr hr1 x w.1+∫t in (0:ℝ)..u,B t)):=congrArg L hR
  have h₂:=scalar_rule (B:=E) C.p L (defect C hr hr1 x w.1) B hB
  change L (∫t in (0:ℝ)..1,delta C hr hr1 x true t w J)=
    ∑j:Clock C.p,clenshawCurtis (gridN C.p) j *
      (L (defect C hr hr1 x w.1)+∫t in Ioc (0:ℝ) (node ((2^C.p)^2) j),L (B t))
  exact h₁.trans h₂

end
end ColdStartV13.VisitImpulseLocalClockSignedRule
#print axioms ColdStartV13.VisitImpulseLocalClockSignedRule.pointwise
