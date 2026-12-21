import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite Hilbert–Schmidt Gram budgets for the Appendix B test. -/

namespace ColdStartV13.VisitGramGeometry

open Finset Real InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {I J : Type*} [Fintype I] [Fintype J]

def hsSq (e : OrthonormalBasis I ℝ E) (L : E →L[ℝ] F) : ℝ :=
  ∑ i, ‖L (e i)‖^2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hs_nonneg (e : OrthonormalBasis I ℝ E) (L : E →L[ℝ] F) :
    0 ≤ hsSq e L := sum_nonneg fun _ _ => sq_nonneg _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
theorem hs_comp_left (e : OrthonormalBasis I ℝ E) (B : F →L[ℝ] H) (A : E →L[ℝ] F) :
    hsSq e (B.comp A) ≤ ‖B‖^2*hsSq e A := by
  unfold hsSq
  rw [mul_sum]
  apply sum_le_sum fun i _ => ?_
  rw [comp_apply,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2

theorem hs_adjoint (e : OrthonormalBasis I ℝ E) (f : OrthonormalBasis J ℝ F) (L : E →L[ℝ] F) :
    hsSq f L.adjoint = hsSq e L := by
  unfold hsSq
  simp_rw [← e.sum_sq_inner_right,← f.sum_sq_inner_left]
  simp_rw [adjoint_inner_right]
  rw [sum_comm]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hs_add_le (e : OrthonormalBasis I ℝ E) (A B : E →L[ℝ] F) :
    hsSq e (A+B) ≤ 2*(hsSq e A+hsSq e B) := by
  unfold hsSq
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum fun i _ => ?_
  rw [add_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A (e i)) (B (e i))) 2
  exact h.trans (by nlinarith [sq_nonneg (‖A (e i)‖-‖B (e i)‖)])

def gram (R : E →L[ℝ] F) : E →L[ℝ] E := R.adjoint.comp R

def gramDerivative (R D : E →L[ℝ] F) : E →L[ℝ] E :=
  R.adjoint.comp D + D.adjoint.comp R

theorem gram_curvature_bound (e : OrthonormalBasis I ℝ E) (R : E →L[ℝ] F) (H : E →L[ℝ] E) :
    hsSq e ((gram R).comp H) ≤ ‖R‖^2*hsSq e (R.comp H) := by
  unfold gram
  rw [comp_assoc]
  simpa using hs_comp_left e R.adjoint (R.comp H)

theorem gram_operator_bound (R : E →L[ℝ] F) : ‖gram R‖ ≤ ‖R‖^2 := by
  unfold gram
  simpa only [LinearIsometryEquiv.norm_map, ← pow_two] using opNorm_comp_le R.adjoint R

theorem gram_derivative_bound (e : OrthonormalBasis I ℝ E) (R D : E →L[ℝ] F) :
    hsSq e (gramDerivative R D) ≤ 4*‖R‖^2*hsSq e D := by
  have h₁ : hsSq e (R.adjoint.comp D) ≤ ‖R‖^2*hsSq e D := by
    simpa using hs_comp_left e R.adjoint D
  have he : (R.adjoint.comp D).adjoint = D.adjoint.comp R := by simp
  have h₂ : hsSq e (D.adjoint.comp R) ≤ ‖R‖^2*hsSq e D := by
    rw [← he,hs_adjoint e e]
    exact h₁
  unfold gramDerivative
  exact (hs_add_le e _ _).trans (by linarith)

theorem gram_derivative_total_bound (e : OrthonormalBasis I ℝ E) (R : E →L[ℝ] F)
    {A : Type*} [Fintype A] (D : A → E →L[ℝ] F) :
    ∑ a, hsSq e (gramDerivative R (D a)) ≤ 4*‖R‖^2*(∑ a, hsSq e (D a)) := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => gram_derivative_bound e R (D i)

end
end ColdStartV13.VisitGramGeometry
