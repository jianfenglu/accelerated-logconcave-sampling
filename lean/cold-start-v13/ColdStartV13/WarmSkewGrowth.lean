import ColdStartV13.WarmOffDiagonalSkew
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Exact difference between warm and fresh rowwise skew velocities.
All derivatives of the skew tensor cancel in this comparison. -/
namespace ColdStartV13.WarmSkewGrowth
open InnerProductSpace ColdStartV13.ClockWeightedSkew
open ColdStartV13.WarmClockFibre ColdStartV13.LocalZeroGainLag
open scoped BigOperators
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Comparison of warm and fresh skew velocities without differentiating
the coefficient field: the DA terms in the two actual adjoints cancel. -/
theorem skew_difference_bound (b : Module.Basis ι ℝ (E×E)) (U V : (E×E)→ℝ)
    (K : (E×E)→(E×E)→L[ℝ](E×E)) (z : E×E) :
    ‖skewVelocity b U K z-skewVelocity b V K z‖ ≤
      ‖fderiv ℝ U z-fderiv ℝ V z‖*‖K z‖*(∑ i,‖b i‖^2) := by
  rw [skewVelocity,skewVelocity,← Finset.sum_sub_distrib]
  simp_rw [sub_sub_sub_cancel_right,← sub_smul]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := ((fderiv ℝ U z-fderiv ℝ V z).le_opNorm (b i))
  rw [sub_apply] at h
  rw [norm_smul]
  exact (mul_le_mul h ((K z).le_opNorm (b i)) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem skew_linear_from_actual_scores (b : Module.Basis ι ℝ (E×E)) (U V : (E×E)→ℝ)
    (K : (E×E)→(E×E)→L[ℝ](E×E)) {C₁ C₂ C₃ C₄ : ℝ}
    (hU : ∀ z,‖fderiv ℝ U z‖≤C₁*(1+‖z‖)) (hV : ∀ z,‖fderiv ℝ V z‖≤C₂*(1+‖z‖))
    (hK : ∀ z,‖K z‖≤C₃) (hF : ∀ z,‖skewVelocity b V K z‖≤C₄*(1+‖z‖)) :
    ∀ z,‖skewVelocity b U K z‖ ≤
      (C₄+(C₁+C₂)*C₃*(∑ i,‖b i‖^2))*(1+‖z‖) := by
  intro z
  have hG := (norm_sub_le (fderiv ℝ U z) (fderiv ℝ V z)).trans (add_le_add (hU z) (hV z))
  have hh : ‖skewVelocity b U K z-skewVelocity b V K z‖≤
      (C₁*(1+‖z‖)+C₂*(1+‖z‖))*C₃*(∑ i,‖b i‖^2) := by
    refine (skew_difference_bound b U V K z).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul hG (hK z)
      (ContinuousLinearMap.opNorm_nonneg _) ((ContinuousLinearMap.opNorm_nonneg _).trans hG))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ((norm_le_norm_sub_add (skewVelocity b U K z) (skewVelocity b V K z)).trans
    (add_le_add hh (hF z))).trans_eq (by ring)

end
end ColdStartV13.WarmSkewGrowth
