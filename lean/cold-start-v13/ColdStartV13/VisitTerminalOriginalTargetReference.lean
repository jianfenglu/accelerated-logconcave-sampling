import ColdStartV13.VisitTerminalNativeReferencePoly
import ColdStartV13.VisitPositionHessianRoot
import ColdStartV13.GainActualForwardClock
namespace ColdStartV13.VisitTerminalOriginalTargetReference
open Set Real MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.GibbsCurvature
open ColdStartV13.CurvatureBridge (HessianBounds)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_inner hessianRoot_adjoint)
open ColdStartV13.SmoothGibbsCurvature (v13_normalized_posterior_curvature)
open ColdStartV13.GainFieldLipschitz (lipschitz_scaled_gradient)
open private scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz
open private potential_eq_donor density_eq_exp_potential from ColdStartV13.HeatEquation
open scoped ContDiff RealInnerProductSpace NNReal Gradient
noncomputable section
set_option maxHeartbeats 900000
variable {I:Type*}[Fintype I][DecidableEq I]
local notation "X" => V I

/-- Actual target reference, used at r=1 on the incoming X and at
r=sqrt(1-(1/2)^2) on terminal Y. Endpoint assumptions (normalization,
regularity and the square-root Hessian price) are consequences of the
original C¹ target curvature assumptions. -/
theorem actual {U:X→ℝ}{κ a:ℝ}(hk:1≤κ)(ha:0<a)
    (hs:StrongConvexOn univ κ⁻¹ U)(hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:X)(hx:∀x,U x₀≤U x){r:ℝ}(hr:0<r)(hr₁:r≤1):
    let F:=scaledPotential U a
    let μ:=gibbs F
    let J:=smoothedPotential μ r
    ∃hJ:ContDiff ℝ 4 J,
      (∀y,exp (-J y)=ColdStartV13.HeatEquation.density μ (r^2) y) ∧
      C1Poly J ∧ C1Poly (fderiv ℝ J) ∧ Integrable (fun y=>exp (-J y)) volume ∧
      LipschitzWith (⟨a,ha.le⟩:NNReal) (gradient J) ∧
      (∀x v,0≤fderiv ℝ (fderiv ℝ J) x v v) ∧
      (∀y,‖hessianRoot J (hJ.of_le (by norm_num)) y‖≤sqrt a):=by
  intro F μ J
  let a':NNReal:=⟨a,ha.le⟩
  let T:X→L[ℝ]X:=sqrt a • ContinuousLinearMap.id ℝ X
  have hF:ContDiff ℝ 1 F:=hU.comp T.contDiff
  have hS:StrongConvexOn univ (a*κ⁻¹) F:=scaled_strongConvexOn ha.le hs
  have hcv:ConvexOn ℝ univ F:=strongConvexOn_zero.mp (hS.mono (by positivity))
  have hZ:Integrable (fun x=>exp (-F x)) volume:=
    scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hs hU.continuous x₀ hx)
  let : IsProbabilityMeasure μ:=gibbs_probability hZ
  have hGL:LipschitzWith a' (gradient F):=lipschitz_scaled_gradient hU.differentiable_one hLip a'
  have hDL:LipschitzWith a' (fderiv ℝ F):=by
    rw [←toDual_comp_gradient]
    simpa only [one_mul] using (toDual ℝ X).lipschitz.comp hGL
  obtain ⟨hJ,hP,hD,hInt⟩:=VisitTerminalNativeReferencePoly.actual F (show 0<a' from ha) hF hcv hDL hZ hr
  have hJ₄:ContDiff ℝ 4 J:=hJ.of_le (by simp)
  have hJ₂:ContDiff ℝ 2 J:=hJ.of_le (by simp)
  have hB: HessianBounds J (a/(κ+a)) a:=
    (v13_normalized_posterior_curvature hk ha hr hr₁ hs hU.differentiable_one hLip x₀ hx).2.1
  have hPos:∀x v,0≤fderiv ℝ (fderiv ℝ J) x v v:=fun x v=>
    (show 0≤(a/(κ+a))*‖v‖^2 by positivity).trans (hB x v).1
  have he:J=ColdStartV13.HeatEquation.potential μ (r^2):=by rw [potential_eq_donor];rfl
  refine ⟨hJ₄,fun y=>?_,hP,hD,hInt,
    gradient_lipschitz_of_bounds hJ₂ (by positivity) ha.le hB,hPos,fun y=>?_⟩
  · rw [he]
    exact (congrFun (density_eq_exp_potential μ (sq_pos_of_pos hr)) y).symm
  · let R:=hessianRoot J hJ₂ y
    change ‖R‖≤sqrt a
    refine ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) (fun v=>?_)
    have H:=hessianRoot_inner J hJ₂ hPos y v v
    rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at H
    change ‖R v‖^2=fderiv ℝ (fderiv ℝ J) y v v at H
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,sq_sqrt ha.le,H]
    exact (hB y v).2
end
end ColdStartV13.VisitTerminalOriginalTargetReference
#print axioms ColdStartV13.VisitTerminalOriginalTargetReference.actual
