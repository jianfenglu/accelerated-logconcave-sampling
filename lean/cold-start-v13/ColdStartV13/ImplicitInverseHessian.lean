import ColdStartV13.ImplicitRowMap

/-! Operator-norm Hessian bounds for the actual inverse arising in
a coupled force table. The derivative bound follows by subtracting
the two exact inverse Jacobians, not by assuming a uniform higher jet. -/
namespace ColdStartV13.ImplicitInverseHessian
open scoped ContDiff NNReal
noncomputable section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

omit [CompleteSpace B] in
theorem inverse_derivative_lipschitz {R S : B→B}
    (hRS : ∀ x,R (S x)=x) (hSR : ∀ x,S (R x)=x)
    (hR : Differentiable ℝ R) (hS : Differentiable ℝ S) {k L : NNReal}
    (hLipS : LipschitzWith k S) (hLipDR : LipschitzWith L (fderiv ℝ R)) :
    LipschitzWith (k^3*L) (fderiv ℝ S) := by
  let P := fderiv ℝ S
  let Q := fun x => fderiv ℝ R (S x)
  have hl (x : B) : P x*Q x=1 := by
    have hh := (hS (R (S x))).hasFDerivAt.comp (S x) (hR (S x)).hasFDerivAt
    rw [hRS] at hh
    have he : S∘R = id := funext hSR
    rw [he] at hh
    exact hh.unique (hasFDerivAt_id _)
  have hr (x : B) : Q x*P x=1 := by
    have hh := (hR (S x)).hasFDerivAt.comp x (hS x).hasFDerivAt
    have he : R∘S = id := funext hRS
    rw [he] at hh
    exact hh.unique (hasFDerivAt_id _)
  have hD (x y : B) : P x-P y=P x*(Q y-Q x)*P y := by
    rw [mul_sub,sub_mul,mul_assoc _ (Q y), hr y,mul_one,hl x,one_mul]
  have hk (x : B) : ‖P x‖≤k := (hS x).hasFDerivAt.le_of_lipschitz hLipS
  have hQ (x y : B) : ‖Q y-Q x‖≤(L:ℝ)*((k:ℝ)*‖x-y‖) := by
    have h := (hLipDR.norm_sub_le (S y) (S x)).trans
      (mul_le_mul_of_nonneg_left (hLipS.norm_sub_le y x) L.coe_nonneg)
    simpa only [norm_sub_rev y x] using h
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist (P x) (P y) ≤ _
  rw [dist_eq_norm,dist_eq_norm,hD]
  calc
    _ ≤ (‖P x‖*‖Q y-Q x‖)*‖P y‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ((k:ℝ)*((L:ℝ)*((k:ℝ)*‖x-y‖)))*(k:ℝ) := by
      gcongr
      · exact hk _
      · exact hQ _ _
      · exact hk _
    _ = _ := by push_cast; ring

end
end ColdStartV13.ImplicitInverseHessian
