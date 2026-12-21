import ColdStartV13.VisitImpulseLocalClockRawFields

/-! A continuous, directly measurable representative for the original
pre-IBP local-clock integrand. The fitted-position spatial derivatives
cancel algebraically; no score term or source direction is discarded. -/
namespace ColdStartV13.VisitImpulseLocalClockIntegrandForm
open Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalClockRawFields
open ColdStartV13.LocalResidualNodes ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.VisitFreshFittedClock
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "T"=>ℝ×(E×Z)

def raw (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (t:ℝ) (z v:Z):E :=
  -(1/2:ℝ) • fderiv ℝ (out C r x) (clockRow C hr hr1 x false t z) (dotRow C hr hr1 x false t z)-
    fderiv ℝ (dotRow C hr hr1 x true t) z v

theorem eq_raw (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (z v:Z)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    fderiv ℝ (fun y:Z=>localResidual C.frame hr hr1 t (x,y)) z v-
      (1/2:ℝ) • fderiv ℝ (out C r x) (clockRow C hr hr1 x false t z)
        (delta C hr hr1 x false t z v)=raw C hr hr1 x t z v :=by
  let F:=out C r x
  let Cfit:=clockRow C hr hr1 x false
  have hF:ContDiff ℝ 1 F:=smooth_out C hr x
  have hC:=((pos_jets C hr hr1 x ht).1.differentiable one_ne_zero z).hasFDerivAt
  have hFD:=((hF.differentiable one_ne_zero (Cfit t z)).hasFDerivAt).comp z hC
  have hA:90≤C.A:=by have:=C.hA;omega
  have hs:HasFDerivAt (dotRow C hr hr1 x true t) (fderiv ℝ (dotRow C hr hr1 x true t) z) z:=
    ((rows hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode true true x ht).2.1.differentiable
      (by simp) z).hasFDerivAt
  have he:(fun y:Z=>localResidual C.frame hr hr1 t (x,y))=fun y=>
      (1/2:ℝ) • (q0 C r x-F (Cfit t y))-dotRow C hr hr1 x true t y:=
    funext (residual_read C hr hr1 x t)
  have hR:HasFDerivAt (fun y:Z=>(1/2:ℝ) • (q0 C r x-F (Cfit t y))-dotRow C hr hr1 x true t y)
      ((1/2:ℝ) • (-(fderiv ℝ F (Cfit t z)).comp (fderiv ℝ (Cfit t) z))-
        fderiv ℝ (dotRow C hr hr1 x true t) z) z:=
    ((hFD.const_sub (q0 C r x)).const_smul (1/2:ℝ)).sub hs
  unfold raw delta
  rw [he,hR.fderiv]
  simp only [Cfit,F,sub_apply,smul_apply,
    ContinuousLinearMap.comp_apply,neg_apply,map_sub]
  module

theorem continuous (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    Continuous (fun b:T×Z=>raw C hr hr1 b.1.2.1 b.1.1 b.1.2.2 b.2):=by
  obtain ⟨_,hDotC,_,_,hDDotG⟩:=VisitImpulseLocalClockJointRows.actual C hr hr1
  have hOut:Continuous (fun b:T=>fderiv ℝ (out C r b.2.1) (clockRow C hr hr1 b.2.1 false b.1 b.2.2)):=
    (VisitImpulseLocalClockRawFields.actual C hr hr1).2.1
  exact (((hOut.comp continuous_fst).clm_apply (hDotC.comp continuous_fst)).const_smul
    (-(1/2:ℝ))).sub ((hDDotG.comp continuous_fst).clm_apply continuous_snd)

end
end ColdStartV13.VisitImpulseLocalClockIntegrandForm
#print axioms ColdStartV13.VisitImpulseLocalClockIntegrandForm.eq_raw
#print axioms ColdStartV13.VisitImpulseLocalClockIntegrandForm.continuous
