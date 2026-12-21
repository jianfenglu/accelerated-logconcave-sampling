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

theorem rawSliceCont (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (w J:Z):
    Continuous (fun t=>raw C hr hr1 x t w J):=by
  let A:ℝ→(ℝ×(E×Z))×Z:=fun t=>((t,(x,w)),J)
  have hi:Continuous (id:ℝ→ℝ):=continuous_id
  have hC:Continuous (fun _ :ℝ=>(x,w)):=continuous_const
  have hP:Continuous (fun t:ℝ=>(t,(x,w))):=hi.prodMk hC
  have hJ:Continuous (fun _ :ℝ=>J):=continuous_const
  have hA:Continuous A:=hP.prodMk hJ
  let V:(ℝ×(E×Z))×Z→E:=fun u=>raw C hr hr1 u.1.2.1 u.1.1 u.1.2.2 u.2
  have hV:Continuous V:=VisitImpulseLocalClockIntegrandForm.continuous C hr hr1
  change Continuous (V ∘ A)
  exact hV.comp hA


end
end ColdStartV13.VisitImpulseLocalClockSignedRule
#print axioms ColdStartV13.VisitImpulseLocalClockSignedRule.rawSliceCont
