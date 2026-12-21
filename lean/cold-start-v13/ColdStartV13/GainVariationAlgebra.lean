import ColdStartV13.GainGlobal

/-!
# Algebra of inverting a variational equation

Solve the inverse linear differential equation rather than differentiating
a separately assumed operator-inversion map. Product differentiation
then gives the sign and cancellation in the center variation.
-/

open Set Filter
open scoped NNReal Topology

namespace ColdStartV13.GainVariationAlgebra

noncomputable section

variable {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private local instance : NormedAddCommGroup (W→L[ℝ]W) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (W→L[ℝ]W) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (X→L[ℝ]W) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (X→L[ℝ]W) := ContinuousLinearMap.toNormedSpace

/-- The tangent propagator's inverse solves the right-multiplied linear
ODE with a minus sign. In finite dimensions this left inverse is also
the inverse, but the identity does not require finite dimension. -/
theorem inverse_variation_ode {a b : ℝ} (hab : a < b)
    (A B : ℝ → W→L[ℝ]W) (K : ℝ≥0)
    (hA : ContinuousOn A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hB₀ : B a = ContinuousLinearMap.id ℝ W)
    (hB : ∀ t ∈ Icc a b, HasDerivWithinAt B ((A t).comp (B t)) (Icc a b) t) :
    ∃ J : ℝ → W→L[ℝ]W, J a = ContinuousLinearMap.id ℝ W ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt J (-((J t).comp (A t))) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, (J t).comp (B t) = ContinuousLinearMap.id ℝ W := by
  let f := fun t : ℝ => fun J : W→L[ℝ]W => -(J.comp (A t))
  have hL (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith K (f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro U V
    rw [dist_eq_norm,dist_eq_norm]
    change ‖-(U.comp (A t)) - (-(V.comp (A t)))‖ ≤ _
    rw [show -(U.comp (A t)) - (-(V.comp (A t))) = -((U-V).comp (A t)) by
      rw [ContinuousLinearMap.sub_comp]; abel, norm_neg]
    exact ((U-V).opNorm_comp_le (A t)).trans
      ((mul_le_mul_of_nonneg_left (hK t ht) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hCt (U : W→L[ℝ] W) : ContinuousOn (fun t => f t U) (Icc a b) :=
    (continuousOn_const.clm_comp hA).neg
  have h0 (t : ℝ) (_ : t ∈ Icc a b) : ‖f t 0‖ ≤ (0:ℝ≥0) := by simp [f]
  obtain ⟨J,hJ₀,hJ⟩ := ColdStartV13.GainGlobal.ode_on_compact_right f hab K 0 hL hCt h0
    (ContinuousLinearMap.id ℝ W)
  have hProd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => (J s).comp (B s)) 0 (Icc a b) t := by
    have h := (hJ t ht).clm_comp (hB t ht)
    refine h.congr_deriv ?_
    simp [f,ContinuousLinearMap.comp_assoc]
  refine ⟨J,hJ₀,hJ,fun t ht => ?_⟩
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hProd
    (fun _ _ => by simp : ∀ t ∈ Icc a b, ‖(0:W→L[ℝ]W)‖ ≤ (0:ℝ))
    (convex_Icc a b) (left_mem_Icc.mpr hab.le) ht
  simp only [zero_mul,norm_le_zero_iff,sub_eq_zero,hJ₀,hB₀,ContinuousLinearMap.id_comp] at hh
  exact hh

omit [CompleteSpace W] in
/-- Eq. (variation)'s operator cancellation. If C is the external-center
variation and A is the spatial derivative of the field, the A terms
cancel in the derivative of M = −J C. -/
theorem center_variation_neg_inverse_product {a b : ℝ}
    (A J : ℝ → W→L[ℝ]W) (C D : ℝ → X→L[ℝ]W)
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J (-((J t).comp (A t))) (Icc a b) t)
    (hC : ∀ t ∈ Icc a b, HasDerivWithinAt C ((A t).comp (C t)+D t) (Icc a b) t)
    (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => -((J s).comp (C s))) (-((J t).comp (D t))) (Icc a b) t := by
  refine ((hJ t ht).clm_comp (hC t ht)).neg.congr_deriv ?_
  simp [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_add]

end
end ColdStartV13.GainVariationAlgebra
