import ColdStartV13.VisitAdjointRootGrowth
import ColdStartV13.VisitPositionAugmentedHessian

namespace ColdStartV13.VisitAdjointRootGrowth
open Finset ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_inner hessianRoot_adjoint)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot hNRoot_budget)
open scoped RealInnerProductSpace ContDiff
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

omit [DecidableEq I] in
/-- Polynomial growth of the actual canonical augmented Hessian root
from the raw Hessian and position derivatives of N. -/
theorem augmented_root_polynomial (J : V I → ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x z, 0 ≤ fderiv ℝ (fderiv ℝ J) x z z)
    (N : V I → V K →L[ℝ] V I) (n : ℕ)
    {CH CN : ℝ} (hCH : 0 ≤ CH) (hCN : 0 ≤ CN)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ J) x‖ ≤ CH*(1+‖x‖)^n)
    (hN : ∀ x i, ‖fderiv ℝ N x (std i)‖ ≤ CN*(1+‖x‖)^n) :
    ∀ x, ‖hNRoot J hJ N x‖ ≤ (1+CH+(Fintype.card I:ℝ)*CN^2)*(1+‖x‖)^n := by
  intro x
  refine root_form_growth _ _ (fun i => fderiv ℝ N x (std i))
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))) hCH hCN (hH x) (hN x) ?_
  intro z
  have h := hessianRoot_inner J hJ hPSD x z z
  rw [hessianRoot_adjoint, real_inner_self_eq_norm_sq] at h
  rw [hNRoot_budget J hJ hPSD N x z, h]

end
end ColdStartV13.VisitAdjointRootGrowth

