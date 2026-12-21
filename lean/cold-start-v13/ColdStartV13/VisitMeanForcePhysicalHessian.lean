import ColdStartV13.VisitMeanForceHessianSquare
import ColdStartV13.VisitStackAmbientCurvature

/-! The actual Gaussian-smoothed prior gradient and its exact tested
Hessian at the leaf. No finite-difference or surrogate Hessian. -/
namespace ColdStartV13.VisitMeanForcePhysicalHessian
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.SmoothGibbsCurvature ColdStartV13.VisitStackAmbientCurvature
open ColdStartV13.VisitMeanForceHessianSquare
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

theorem gradient_clm (F:E→ℝ) (hF:ContDiff ℝ 2 F) (x:E):
    let H:=fderiv ℝ (gradient F) x
    H.IsSymmetric ∧ ∀u v,inner ℝ (H u) v=fderiv ℝ (fderiv ℝ F) x u v:=by
  intro H
  let R:StrongDual ℝ E→L[ℝ]E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hH:H=R.comp (fderiv ℝ (fderiv ℝ F) x):=
    (R.hasFDerivAt.comp x ((hF.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt).fderiv
  have hA(u v:E):inner ℝ (H u) v=fderiv ℝ (fderiv ℝ F) x u v:=by
    rw [hH,ContinuousLinearMap.comp_apply]
    exact toDual_symm_apply
  refine ⟨?_,hA⟩
  intro u v
  change inner ℝ (H u) v=inner ℝ u (H v)
  calc
    inner ℝ (H u) v = fderiv ℝ (fderiv ℝ F) x u v := hA u v
    _ = fderiv ℝ (fderiv ℝ F) x v u := hF.contDiffAt.isSymmSndFDerivAt (by norm_num) u v
    _ = inner ℝ u (H v) := (hA v u).symm.trans (real_inner_comm _ _)

theorem actual {U:E→ℝ} {κ a:ℝ} (hk:1≤κ) (ha:0<a) (ha₁:a≤1)
    (hU:ContDiff ℝ 1 U) (hs:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (P:Point d)
    {ξ t c J:ℝ} (hξ:0≤ξ) (hξ₁:ξ≤1) (ht:|t|≤1)
    (z W:E) (hT:t^2*energy U a P z≤J) (hW:‖W‖^2≤c*a*J):
    let Q:=gradient (smoothedPotential (gibbs (scaledPotential U a)) P.radius)
    let H:=fderiv ℝ Q P.atPosition
    ContDiff ℝ 1 Q ∧ ‖ξ • (t • z+W)+H (t • z+W)‖^2≤
      4*(ξ^2*‖z‖^2+(1+2*c)*a*J):=by
  intro Q H
  let p:=gibbs (scaledPotential U a)
  let :IsProbabilityMeasure p:=
    (v13_normalized_posterior_curvature hk ha P.pos P.upper hs
      (hU.differentiable one_ne_zero) hLip x₀ hmode).1
  let F:=smoothedPotential p P.radius
  have hF:ContDiff ℝ 2 F:=smoothedPotential_contDiff p P.pos
  have hQ:ContDiff ℝ 1 Q:= (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hF.fderiv_right (m:=1) (by norm_num))
  have hDer:=gradient_clm F hF P.atPosition
  have hEn (v:E):inner ℝ v (H v)=energy U a P v:=by
    rw [real_inner_comm]
    exact hDer.2 v v
  have hCur (v:E):0≤energy U a P v ∧ energy U a P v≤a*‖v‖^2:=
    point_energy hk ha hs (hU.differentiable one_ne_zero) hLip x₀ hmode P v
  exact ⟨hQ,velocity H hDer.1 (fun v=>by rw [hEn]; exact (hCur v).1)
    ha.le ha₁ hξ hξ₁ ht (fun v=>by rw [hEn]; exact (hCur v).2) z W
    (by rwa [hEn]) hW⟩

end
end ColdStartV13.VisitMeanForcePhysicalHessian
#print axioms ColdStartV13.VisitMeanForcePhysicalHessian.gradient_clm
#print axioms ColdStartV13.VisitMeanForcePhysicalHessian.actual
