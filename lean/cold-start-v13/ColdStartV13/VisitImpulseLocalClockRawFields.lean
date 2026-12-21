import ColdStartV13.VisitImpulseLocalClockJointRows

/-! The actual Rloc, Δ_C, Df_out and derivative of the spare velocity
read on the true full time/tape chart. Time regularity is joint with
the physical center and both W/G, before taking a conditional law. -/
namespace ColdStartV13.VisitImpulseLocalClockRawFields
open Finset Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.VisitImpulseLocalClockJointRows ColdStartV13.VisitImpulseLocalResidualRegularity
open ColdStartV13.LocalResidualNodes
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.GainSkewScalar ColdStartV13.VisitShift
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "Y"=>E×Z
local notation "T"=>ℝ×Y

theorem out_joint (C:Data d) {r:ℝ} (hr:0<r):
    ContDiff ℝ 2 (fun z:E×E=>out C r z.1 z.2):=by
  have hq:0<C.q:=C.frame.q_pos
  have hqq:=C.frame.q_ceil
  have haux:0≤1-(C.q^2)^2:=by nlinarith [sq_nonneg C.q,mul_self_le_mul_self (sq_nonneg C.q) hqq]
  have hs:sqrt (1-(endpoint (C.q^2))^2)=C.q^2:=by
    rw [endpoint,sq_sqrt haux,sub_sub_cancel,sqrt_sq (sq_nonneg C.q)]
  unfold out axisForce
  rw [hs,←force_eq C]
  exact (force_two C (mul_pos hr (sq_pos_of_pos hq))).comp
    (contDiff_fst.add (contDiff_snd.const_smul (r*endpoint (C.q^2))))

theorem output_derivative (C:Data d) {r:ℝ} (hr:0<r):
    Continuous (fun z:E×E=>fderiv ℝ (out C r z.1) z.2):=by
  let J:=ContinuousLinearMap.inr ℝ E E
  let F:=fun z:E×E=>out C r z.1 z.2
  have hF:ContDiff ℝ 2 F:=out_joint C hr
  have he(z:E×E):fderiv ℝ (out C r z.1) z.2=(fderiv ℝ F z).comp J:=by
    have hJ:HasFDerivAt (fun u:E=>(z.1,u)) J z.2:=by
      simpa only [J,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero]
        using ((J.hasFDerivAt (x:=z.2)).const_add (z.1,0))
    exact (((hF.differentiable (by norm_num) z).hasFDerivAt).comp z.2 hJ).fderiv
  simp_rw [he]
  exact ((hF.fderiv_right (m:=1) (by norm_num)).continuous).clm_comp continuous_const

set_option maxHeartbeats 350000 in
theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) :
    Continuous (fun b:T=>localResidual C.frame hr hr1 b.1 b.2) ∧
    Continuous (fun b:T=>fderiv ℝ (out C r b.2.1) (clockRow C hr hr1 b.2.1 false b.1 b.2.2)) ∧
    Continuous (fun b:T×Z=>VisitImpulseLocalLeadingClock.delta C hr hr1 b.1.2.1 false b.1.1 b.1.2.2 b.2) :=by
  obtain ⟨hC,hCdot,hGdot,hDC,_⟩:=VisitImpulseLocalClockJointRows.actual C hr hr1
  let B:=fun b:T=>(b.2.1,clockRow C hr hr1 b.2.1 false b.1 b.2.2)
  have hB:Continuous B:=continuous_snd.fst.prodMk hC
  have h0:Continuous (q0 C r):=by
    unfold q0
    rw [←force_eq C]
    exact (force_two C hr).continuous
  let G:E×E→(E→L[ℝ]E):=fun z=>fderiv ℝ (out C r z.1) z.2
  have hG:Continuous G:=output_derivative C hr
  have hGB:Continuous (G ∘ B):=hG.comp hB
  constructor
  · have he (b:T):localResidual C.frame hr hr1 b.1 b.2=
      (1/2:ℝ) • (q0 C r b.2.1-out C r b.2.1 (B b).2)-dotRow C hr hr1 b.2.1 true b.1 b.2.2:=
      residual_read C hr hr1 b.2.1 b.1 b.2.2
    simp_rw [he]
    exact ((((h0.comp continuous_snd.fst).sub ((out_joint C hr).continuous.comp hB)).const_smul
      (1/2:ℝ)).sub hGdot)
  · constructor
    · change Continuous (G ∘ B)
      exact hGB
    · change Continuous (fun b:T×Z=>dotRow C hr hr1 b.1.2.1 false b.1.1 b.1.2.2-
        fderiv ℝ (clockRow C hr hr1 b.1.2.1 false b.1.1) b.1.2.2 b.2)
      exact (hCdot.comp continuous_fst).sub ((hDC.comp continuous_fst).clm_apply continuous_snd)

end
end ColdStartV13.VisitImpulseLocalClockRawFields
#print axioms ColdStartV13.VisitImpulseLocalClockRawFields.output_derivative
#print axioms ColdStartV13.VisitImpulseLocalClockRawFields.actual
