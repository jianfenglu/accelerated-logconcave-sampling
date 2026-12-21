import ColdStartV13.VisitPositionFixedStackDerivative
import ColdStartV13.VisitStackInverseUniform

namespace ColdStartV13.VisitStackFixedInputPrice
open ContinuousLinearMap
open ColdStartV13.VisitPositionFixedStackChart ColdStartV13.VisitPositionFixedStackDerivative
open ColdStartV13.VisitStackInverseUniform
open scoped ContDiff
noncomputable section
variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- At fixed observed tape, the horizontal raw-array motion costs only
the true displacement derivative; a derivative of a moving observed
target is not present. The attached vector (u,∂A u) costs ≤1 in the
original max-product norm. -/
theorem fixed_position_test_map (e : X×A ≃ X×A) (hp : ∀ z,(e z).1=z.1)
    (he : ContDiff ℝ 1 e) (hi : ContDiff ℝ 1 e.symm) (x : X) (a' : A) {ε : ℝ}
    (hε : 0≤ε) (hs : ε≤1/2)
    (hJ : ‖(arrayJacobian e hp he hi x (input e x a')).toContinuousLinearMap-
      ContinuousLinearMap.id ℝ A‖≤ε)
    (hX : ‖fderiv ℝ (fun y=>output e y (input e x a')) x‖≤ε) :
    let G := fderiv ℝ (fun y=>input e y a') x
    ‖G‖≤2*ε ∧ ‖(ContinuousLinearMap.id ℝ X).prod G‖≤1 := by
  intro G
  have hEq := fixed_observation_input_derivative e hp he hi x a'
  let J := arrayJacobian e hp he hi x (input e x a')
  have hInv := (jacobian_inverse_close J hε hs hJ).1
  have hG : ‖G‖≤2*ε := by
    change G=-(J.symm.toContinuousLinearMap.comp (fderiv ℝ (fun y=>output e y (input e x a')) x)) at hEq
    rw [hEq,norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hInv hX (norm_nonneg _) (by norm_num))
  refine ⟨hG,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  simp only [prod_apply,id_apply,Prod.norm_def,one_mul,max_le_iff,le_refl,true_and]
  exact (G.le_opNorm u).trans ((mul_le_mul_of_nonneg_right
    (hG.trans (by linarith)) (norm_nonneg _)).trans_eq (one_mul _))

#print axioms fixed_position_test_map
end
end ColdStartV13.VisitStackFixedInputPrice
