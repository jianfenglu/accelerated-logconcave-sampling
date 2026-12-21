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

theorem scalar_rule {B:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (p:ℕ) (L:B→L[ℝ]ℝ) (O:B) (F:ℝ→B) (hF:Continuous F):
    L (localRule p (fun u=>O+∫t in (0:ℝ)..u,F t))=
      ∑j:Clock p,clenshawCurtis (gridN p) j *
        (L O+∫t in Ioc (0:ℝ) (node ((2^p)^2) j),L (F t)):=by
  unfold localRule
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let u:=node ((2^p)^2) j
  have hu:u∈Icc (0:ℝ) 1:=node_mem_unitInterval ((2^p)^2) j
  change L (clenshawCurtis (gridN p) j • (O+∫t in (0:ℝ)..u,F t))=_
  rw [map_smul,map_add,←L.intervalIntegral_comp_comm (hF.intervalIntegrable _ _),
    intervalIntegral.integral_of_le hu.1]
  rfl

theorem vector_rule (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (w:Z) (S:E):
    let J:=velocity C x hr hr1 w-skewScore C hr hr1 x w S
    (∫t in (0:ℝ)..1,delta C hr hr1 x true t w J)=
      localRule C.p (fun u=>defect C hr hr1 x w.1+∫t in (0:ℝ)..u,raw C hr hr1 x t w J):=by
  intro J
  let B:=fun t=>raw C hr hr1 x t w J
  let A:=fun t=>fderiv ℝ (fun q:Z=>ColdStartV13.LocalResidualNodes.localResidual C.frame hr hr1 t (x,q)) w J-
    (1/2:ℝ) • fderiv ℝ (out C r x) (clockRow C hr hr1 x false t w) (delta C hr hr1 x false t w J)
  have hE {u:ℝ} (hu:u∈Icc (0:ℝ) 1):(∫t in (0:ℝ)..u,A t)=(∫t in (0:ℝ)..u,B t):=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu.1] at ht
    exact eq_raw C hr hr1 x w J ⟨ht.1,ht.2.trans hu.2⟩
  have hL:(∫t in (0:ℝ)..1,delta C hr hr1 x true t w J)=
      localRule C.p (fun u=>defect C hr hr1 x w.1+∫t in (0:ℝ)..u,A t):=
    VisitImpulseLocalPhysicalLeading.actual C hr hr1 x w S
  rw [hL]
  unfold localRule
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z:E=>clenshawCurtis (gridN C.p) j • (defect C hr hr1 x w.1+z))
    (hE (node_mem_unitInterval ((2^C.p)^2) j))


end
end ColdStartV13.VisitImpulseLocalClockSignedRule
#print axioms ColdStartV13.VisitImpulseLocalClockSignedRule.scalar_rule
#print axioms ColdStartV13.VisitImpulseLocalClockSignedRule.vector_rule
