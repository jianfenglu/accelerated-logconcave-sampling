import ColdStartV13.VisitMeanForceHessianSquare
import ColdStartV13.VisitNativeDirectErrorPrice

/-! Exact finite-basis contraction and a same-measure quantitative
Euclidean bound for the direct Hessian part of the continuous initial-time
derivative, after subtracting its literal s K_* term. -/
namespace ColdStartV13.VisitGainTimeDirectHessian
open Set MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype J]

theorem split_basis (e : OrthonormalBasis J ℝ E) (H : E→L[ℝ]E)
    (hS : H.IsSymmetric) (z Δ h : E) (t s : ℝ) :
    (∑ i,inner ℝ z (e i)*
      (t*inner ℝ (e i) (H Δ)+s*inner ℝ z (H (e i))+inner ℝ h (H (e i))))-
      s*inner ℝ z (H z)=inner ℝ (H z) (t • Δ+h) := by
  have hColumn (i : J) :
      t*inner ℝ (e i) (H Δ)+s*inner ℝ z (H (e i))+inner ℝ h (H (e i))=
        inner ℝ (e i) (H (t • Δ+s • z+h)) := by
    have hz : inner ℝ z (H (e i)) = inner ℝ (e i) (H z) :=
      (hS z (e i)).symm.trans (real_inner_comm _ _)
    have hh : inner ℝ h (H (e i)) = inner ℝ (e i) (H h) :=
      (hS h (e i)).symm.trans (real_inner_comm _ _)
    simp only [hz,hh,map_add,map_smul,inner_add_right,real_inner_smul_right]
  have hΔ : inner ℝ z (H Δ)=inner ℝ (H z) Δ := (hS z Δ).symm
  have hh : inner ℝ z (H h)=inner ℝ (H z) h := (hS z h).symm
  simp only [hColumn]
  rw [e.sum_inner_mul_inner]
  simp only [map_add,map_smul,inner_add_right,real_inner_smul_right,hΔ,hh]
  ring

theorem error_square (t : ℝ) (ht : |t|≤1) (Δ h : E) :
    ‖t • Δ+h‖^2≤2*(‖Δ‖^2+‖h‖^2) := by
  have hN : ‖t • Δ+h‖≤‖Δ‖+‖h‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq (one_mul _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans
    (by nlinarith only [sq_nonneg (‖Δ‖-‖h‖)])

#print axioms split_basis
#print axioms error_square
end
end ColdStartV13.VisitGainTimeDirectHessian
