import ColdStartV13.VisitImpulseLocalClockExactRule
import ColdStartV13.VisitImpulseLocalClockOriginDefect
import ColdStartV13.VisitImpulseNativeDeltaColumn

/-! The native nonzero-score correction does not change the G
component. Thus the exact quadrature identity has precisely the
original opening force defect, not a fresh-G comparison. -/
namespace ColdStartV13.VisitImpulseLocalPhysicalLeading
open MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitImpulseLocalClockExactRule ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.VisitImpulseLocalGPolynomial ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitImpulseLocalClockOriginDefect ColdStartV13.VisitCoefficientCanonicalSkew
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitShift ColdStartV13.GainSkewScalar
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem origin_eq (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (w:Z) (p:E) :
    let v:=velocity C x hr hr1 w-skewScore C hr hr1 x w p
    (1/2:ℝ) • (q0 C r x-out C r x (clockRow C hr hr1 x false 0 w))-v.2 =
      defect C hr hr1 x w.1 := by
  intro v
  have hV:v.2=(1/2:ℝ) • driftV C x hr hr1 w.1:=by simp [v,velocity,skewScore]
  rw [hV,defect_read C hr hr1 x w]
  change (1/2:ℝ) • (q0 C r x-out C r x (clockRow C hr hr1 x false 0 w))-
      (1/2:ℝ) • (q0 C r x-out C r x (flow C hr hr1 (x,w.1) (endpoint (C.q^2))))=_
  simp only [smul_sub]
  abel

theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (w:Z) (p:E) :
    let v:=velocity C x hr hr1 w-skewScore C hr hr1 x w p
    let R:=fun t (z:Z)=>localResidual C.frame hr hr1 t (x,z)
    let F:=out C r x
    let Cfit:=clockRow C hr hr1 x false
    let H:=fun t=>fderiv ℝ (R t) w v-
      (1/2:ℝ) • fderiv ℝ F (Cfit t w) (delta C hr hr1 x false t w v)
    (∫t in (0:ℝ)..1,delta C hr hr1 x true t w v)=
      localRule C.p (fun u=>defect C hr hr1 x w.1+∫t in (0:ℝ)..u,H t) :=by
  intro v R F Cfit H
  have hO:(1/2:ℝ) • (q0 C r x-F (Cfit 0 w))-v.2=defect C hr hr1 x w.1:=
    origin_eq C hr hr1 x w p
  have hLead:(∫t in (0:ℝ)..1,delta C hr hr1 x true t w v)=
      localRule C.p (fun u=>(1/2:ℝ) • (q0 C r x-F (Cfit 0 w))-v.2+∫t in (0:ℝ)..u,H t):=
    leading C hr hr1 x w v
  exact hLead.trans (congrArg (localRule C.p) (funext fun u=>congrArg (fun z:E=>z+∫t in (0:ℝ)..u,H t) hO))

end
end ColdStartV13.VisitImpulseLocalPhysicalLeading
#print axioms ColdStartV13.VisitImpulseLocalPhysicalLeading.origin_eq
#print axioms ColdStartV13.VisitImpulseLocalPhysicalLeading.actual
