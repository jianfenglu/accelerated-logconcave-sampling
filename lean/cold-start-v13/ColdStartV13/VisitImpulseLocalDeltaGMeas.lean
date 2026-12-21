import ColdStartV13.VisitImpulseLocalClockJointRows
import Mathlib.MeasureTheory.Integral.Prod

/-! The original local momentum Δ_G, with its actual derivative in
the physical W/G tape. Its integrated score pairing remains measurable
before any conditional-tape expectation or summation is taken. -/
namespace ColdStartV13.VisitImpulseLocalDeltaGMeas
open Set MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitImpulseLocalLeadingClock
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "T"=>ℝ×(E×Z)

theorem spare_space (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    Continuous (fun b:T=>fderiv ℝ (clockRow C hr hr1 b.2.1 true b.1) b.2.2):=by
  have hG(j):Continuous (fun u=>wgt C false u j):=
    (show Differentiable ℝ (fun u=>wgt C false u j) from
      fun u=>(wgt_dot C u j).differentiableAt).continuous
  have h:=VisitImpulseLocalClockJointRows.read C hr hr1 (ContinuousLinearMap.snd ℝ E E) _ hG
  have he (t:ℝ) (x:E):clockRow C hr hr1 x true t=fun w:Z=>w.2+
      ∑j,wgt C false t j • row C hr hr1 x j w:=funext (value_spare C hr hr1 x t)
  simp_rw [he]
  exact h.2

theorem delta_cont (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    Continuous (fun b:T×Z=>delta C hr hr1 b.1.2.1 true b.1.1 b.1.2.2 b.2):=by
  have h:=VisitImpulseLocalClockJointRows.actual C hr hr1
  have hd:Continuous (fun b:T=>dotRow C hr hr1 b.2.1 true b.1 b.2.2):=h.2.2.1
  have hv:=spare_space C hr hr1
  exact (hd.comp continuous_fst).sub ((hv.comp continuous_fst).clm_apply continuous_snd)

end
end ColdStartV13.VisitImpulseLocalDeltaGMeas
#print axioms ColdStartV13.VisitImpulseLocalDeltaGMeas.spare_space
#print axioms ColdStartV13.VisitImpulseLocalDeltaGMeas.delta_cont
