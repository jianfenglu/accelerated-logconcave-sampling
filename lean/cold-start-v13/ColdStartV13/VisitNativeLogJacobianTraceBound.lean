import ColdStartV13.VisitChartDivergence
import ColdStartV13.VisitStackInverseSecond
import Mathlib.LinearAlgebra.Basis.Prod

namespace ColdStartV13.VisitNativeLogJacobianTraceBound
open InnerProductSpace Module
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitStackInverseSecond
open scoped RealInnerProductSpace BigOperators NNReal

noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Native tape is a product of two Hilbert spaces with the maximum norm.
The trace cost is the exact sum of dimensions, with no change-of-basis
condition factor. -/
theorem native_trace_bound (T : (X×E) →L[ℝ] (X×E)) :
    |LinearMap.trace ℝ (X×E) T.toLinearMap| ≤
      (finrank ℝ X+finrank ℝ E:ℝ)*‖T‖ := by
  let U := stdOrthonormalBasis ℝ X
  let V := stdOrthonormalBasis ℝ E
  let b := U.toBasis.prod V.toBasis
  have hB (i : Fin (finrank ℝ X) ⊕ Fin (finrank ℝ E)) : ‖b i‖ ≤ 1 := by
    cases i with
    | inl i =>
      change max ‖(b (Sum.inl i)).1‖ ‖(b (Sum.inl i)).2‖ ≤ 1
      rw [show (b (Sum.inl i)).1 = U i from Module.Basis.prod_apply_inl_fst _ _ _,
        show (b (Sum.inl i)).2 = 0 from Module.Basis.prod_apply_inl_snd _ _ _,
        U.norm_eq_one,norm_zero]
      simp
    | inr i =>
      change max ‖(b (Sum.inr i)).1‖ ‖(b (Sum.inr i)).2‖ ≤ 1
      rw [show (b (Sum.inr i)).1 = 0 from Module.Basis.prod_apply_inr_fst _ _ _,
        show (b (Sum.inr i)).2 = V i from Module.Basis.prod_apply_inr_snd _ _ _,
        V.norm_eq_one,norm_zero]
      simp
  have hR (y : X×E) (i : Fin (finrank ℝ X) ⊕ Fin (finrank ℝ E)) : |b.repr y i| ≤ ‖y‖ := by
    cases i with
    | inl i =>
      rw [show b.repr y (Sum.inl i) = U.toBasis.repr y.1 i from Module.Basis.prod_repr_inl _ _ _ _]
      change |U.repr y.1 i| ≤ _
      rw [U.repr_apply_apply,← Real.norm_eq_abs]
      calc
        _ ≤ ‖U i‖*‖y.1‖ := norm_inner_le_norm (𝕜:=ℝ) _ _
        _ = ‖y.1‖ := by rw [U.norm_eq_one,one_mul]
        _ ≤ ‖y‖ := le_max_left _ _
    | inr i =>
      rw [show b.repr y (Sum.inr i) = V.toBasis.repr y.2 i from Module.Basis.prod_repr_inr _ _ _ _]
      change |V.repr y.2 i| ≤ _
      rw [V.repr_apply_apply,← Real.norm_eq_abs]
      calc
        _ ≤ ‖V i‖*‖y.2‖ := norm_inner_le_norm (𝕜:=ℝ) _ _
        _ = ‖y.2‖ := by rw [V.norm_eq_one,one_mul]
        _ ≤ ‖y‖ := le_max_right _ _
  rw [LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  simp only [LinearMap.toMatrix_apply,Matrix.diag_apply,ContinuousLinearMap.coe_coe]
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑ i, ‖b.repr (T (b i)) i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (finrank ℝ X) ⊕ Fin (finrank ℝ E), ‖T‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs]
      exact (hR _ _).trans ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hB i)))
    _ = _ := by simp

private local instance {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] :
    NormedAddCommGroup (S →L[ℝ] T) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] :
    NormedSpace ℝ (S →L[ℝ] T) := ContinuousLinearMap.toNormedSpace

private local instance : SeminormedAddCommGroup ((X×E) →L[ℝ] (X×E)) :=
  ContinuousLinearMap.toNormedAddCommGroup.toSeminormedAddCommGroup
private local instance : NormedSpace ℝ ((X×E) →L[ℝ] (X×E)) :=
  ContinuousLinearMap.toNormedSpace
private local instance : Norm ((X×E) →L[ℝ] ((X×E) →L[ℝ] (X×E))) :=
  ContinuousLinearMap.hasOpNorm

/-- Exact dimension-linear spatial log-Jacobian price for either
direction of the true native chart. -/
theorem native_logdet_derivative_bound (C : (X×E) ≃ (X×E))
    (hC : ContDiff ℝ 2 C) (hi : Differentiable ℝ C.symm)
    (x : X×E) :
    ‖fderiv ℝ (logdet C) x‖ ≤
      (finrank ℝ X+finrank ℝ E:ℝ)*‖fderiv ℝ C.symm (C x)‖*
        ‖fderiv ℝ (fderiv ℝ C) x‖ := by
  let n := (finrank ℝ X+finrank ℝ E:ℝ)
  let B := fderiv ℝ C.symm (C x)
  let H := fderiv ℝ (fderiv ℝ C) x
  have hn : 0 ≤ n := by dsimp [n]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hn (norm_nonneg B)) (norm_nonneg H)) fun v => ?_
  rw [Real.norm_eq_abs,chart_logdet_dir C hC hi]
  change |LinearMap.trace ℝ (X×E) (B.comp (H v)).toLinearMap| ≤ n*‖B‖*‖H‖*‖v‖
  calc
    _ ≤ n*‖B.comp (H v)‖ := native_trace_bound _
    _ ≤ n*(‖B‖*‖H v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hn
    _ ≤ n*(‖B‖*(‖H‖*‖v‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (H.le_opNorm _) (norm_nonneg B)) hn
    _ = _ := by ring

#print axioms native_trace_bound
#print axioms native_logdet_derivative_bound
end
end ColdStartV13.VisitNativeLogJacobianTraceBound
