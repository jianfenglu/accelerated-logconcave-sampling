import ColdStartV13.V13SignedAngularMaterialTools
import ColdStartV13.GainActualForwardClock
import ColdStartV13.V13SignedAngularAdjointRegularity
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open ColdStartV13.GainPath ColdStartV13.GainFieldLipschitz ColdStartV13.GainCenterField
open ColdStartV13.ObservationDerivatives ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock
open ColdStartV13.GaussianSobolev ColdStartV13.RegSpaceForceIdentity
namespace ColdStartV13.SignedAngularHessianDrift
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι

/-- The material derivative in a physical gain direction is priced
through the actual endpoint force Hessian, not an extra width mark. -/
theorem centerJacobian_actual {U:E→ℝ} {κ a r:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (g h:Gain) (hg:g∈disk) (p:State E) (v:E) :
    let F:=scaledPotential U a
    let H:=fderiv ℝ (posteriorForce F (r*radius g)) (liftedCenter r g p);
    -(centerJacobian (gibbs F) r g h p v)=((r*h.1) • H v,(r*h.2) • H v) := by
  intro F H
  let a₀:NNReal:=⟨a,ha.le⟩
  have hF:ContDiff ℝ 1 F:= by
    have hs:ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E→L[ℝ]E):=ContinuousLinearMap.contDiff _
    exact hU.comp hs
  have hFL:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hZ:=scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hs:0<r*radius g:=mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr hg))
  have he:meanForce (gibbs F) F (r*radius g)=posteriorForce F (r*radius g):=
    funext (meanForce_eq_gradient_smoothed hF hFL hZ hs)
  have hd:=(meanForce_hasFDerivAt hF hFL hZ hs (liftedCenter r g p)).fderiv
  rw [he] at hd
  have hdv:=congrArg (fun L:E→L[ℝ]E=>L v) hd
  simp only [ContinuousLinearMap.comp_apply] at hdv
  simp [centerJacobian,velocityLinear,H,hdv]
end
end ColdStartV13.SignedAngularHessianDrift
#print axioms ColdStartV13.SignedAngularHessianDrift.centerJacobian_actual

