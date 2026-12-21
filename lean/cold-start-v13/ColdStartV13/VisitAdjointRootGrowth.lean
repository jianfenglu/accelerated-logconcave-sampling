import ColdStartV13.GaussianSobolev
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace ColdStartV13.VisitAdjointRootGrowth
open Finset ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open scoped RealInnerProductSpace
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K]

local notation "X" => V I
local notation "D" => X →L[ℝ] (X →L[ℝ] ℝ)

/-- Norm growth of a PSD square root measured by its exact quadratic
form. The input square identity is later instantiated with the canonical
augmented curvature root, not an auxiliary matrix. -/
theorem root_form_growth (A : X →L[ℝ] X) (H : D)
    (N : I → V K →L[ℝ] X) {b : ℝ} (hb : 1 ≤ b)
    {CH CN : ℝ} (hCH : 0 ≤ CH) (hCN : 0 ≤ CN)
    (hH : ‖H‖ ≤ CH*b) (hN : ∀ i, ‖N i‖ ≤ CN*b)
    (hEq : ∀ z, ‖A z‖^2 = H z z + ∑ i, ‖(N i).adjoint z‖^2) :
    ‖A‖ ≤ (1+CH+(Fintype.card I:ℝ)*CN^2)*b := by
  let c := (Fintype.card I:ℝ)
  let B := 1+CH+c*CN^2
  have hC₀ : 0 ≤ c := Nat.cast_nonneg _
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [mul_nonneg hC₀ (mul_nonneg hCN hCN)]
  have hb₀ : 0 ≤ b := (zero_le_one (α := ℝ)).trans hb
  apply A.opNorm_le_bound (show 0 ≤ B*b from mul_nonneg (by linarith) hb₀)
  intro z
  have hZ : 0 ≤ ‖z‖ := norm_nonneg _
  have hH' : H z z ≤ CH*b*‖z‖^2 := calc
    _ ≤ ‖H z z‖ := le_abs_self _
    _ ≤ ‖H z‖*‖z‖ := (H z).le_opNorm z
    _ ≤ (‖H‖*‖z‖)*‖z‖ := mul_le_mul_of_nonneg_right (H.le_opNorm z) hZ
    _ ≤ ((CH*b)*‖z‖)*‖z‖ := by gcongr
    _ = _ := by ring
  have hN' (i : I) : ‖(N i).adjoint z‖^2 ≤ (CN*b*‖z‖)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h := (N i).adjoint.le_opNorm z
    have hAdj := (adjoint : (V K →L[ℝ] X) ≃ₗᵢ[ℝ] X →L[ℝ] V K).norm_map (N i)
    rw [show ‖(N i).adjoint‖ = ‖N i‖ from hAdj] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hN i) hZ)
  have hSum : ∑ i, ‖(N i).adjoint z‖^2 ≤ c*(CN*b*‖z‖)^2 := by
    exact (sum_le_sum (fun i _ => hN' i)).trans_eq (by simp [c])
  rw [←sq_le_sq₀ (norm_nonneg (A z)) (mul_nonneg (mul_nonneg (by linarith : 0 ≤ B) hb₀) hZ)] 
  rw [hEq]
  calc
    _ ≤ CH*b*‖z‖^2 + c*(CN*b*‖z‖)^2 := add_le_add hH' hSum
    _ ≤ ((CH+c*CN^2)*b^2)*‖z‖^2 := by
      have hh : CH*b ≤ CH*b^2 := by nlinarith [mul_nonneg hCH (mul_nonneg hb₀ (sub_nonneg.mpr hb))]
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖z‖)]
    _ ≤ (B*b*‖z‖)^2 := by
      have hBB : CH+c*CN^2 ≤ B^2 := by dsimp [B] at hB ⊢; nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hBB
        (mul_nonneg (sq_nonneg b) (sq_nonneg ‖z‖))]

end
end ColdStartV13.VisitAdjointRootGrowth


