import Mathlib.Analysis.InnerProductSpace.Calculus

namespace ColdStartV13.VisitHessianEnergy
open InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Source curvature bounds (0preceq Hpreceq aI) imply the tested
form of (H^2preceq aH); unlike a plain operator-norm bound this
retains the actual row Hessian energy. -/
theorem squared_hessian_test_bound (H : E →L[ℝ] E) {a : ℝ} (ha : 0 < a)
    (hSym : ∀ u v : E, ⟪H u,v⟫_ℝ = ⟪u,H v⟫_ℝ)
    (hPos : ∀ x, 0 ≤ ⟪x,H x⟫_ℝ)
    (hUpper : ∀ x, ⟪x,H x⟫_ℝ ≤ a * ‖x‖ ^ 2) (x : E) :
    ‖H x‖ ^ 2 ≤ a * ⟪x,H x⟫_ℝ := by
  have h := hPos (a • x - H x)
  have h0 : ⟪H x, H x⟫_ℝ = ‖H x‖^2 := real_inner_self_eq_norm_sq _
  have h1 : ⟪x, H (H x)⟫_ℝ = ‖H x‖^2 := (hSym x (H x)).symm.trans h0
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, h0, h1] at h
  have hu := hUpper (H x)
  have hh : 0 ≤ a*(a*⟪x,H x⟫_ℝ - ‖H x‖^2) := by
    nlinarith [mul_assoc a a ⟪x,H x⟫_ℝ]
  exact sub_nonneg.mp ((nonneg_of_mul_nonneg_right hh ha) : 0 ≤ a*⟪x,H x⟫_ℝ - ‖H x‖^2)

end ColdStartV13.VisitHessianEnergy
