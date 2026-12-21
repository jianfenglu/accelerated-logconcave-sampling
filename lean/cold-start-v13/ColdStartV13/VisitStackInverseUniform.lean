import ColdStartV13.VisitStackBudget
import ColdStartV13.VisitPositionFixedJacobianHessian

namespace ColdStartV13.VisitStackInverseUniform
open ContinuousLinearMap
open ColdStartV13.VisitScheduledAccuracy ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitStackBudget
open scoped NNReal

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Numerical smallness with capacity to invert and pay two sides;
not just the weaker bound by one used in the multiplicative list lemma. -/
theorem scheduled_quarter {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K) :
    let q := Precision.q A K
    let a := Precision.a A K
    let D := 3*14680064*q⁻¹^9*a
    ((K:ℝ)+1)*(1+2*(K:ℝ))*D ≤ 1/4 := by
  intro q a D
  have hs := (schedule_stack_small hA hK hdy hCut).2
  have h := scheduled_row_inputs hA hK hdy hCut
  have hq : 0<q := h.2.1
  have hq' : q≤1/2 := h.2.2.1
  have ha : a≤q^90 := pow_le_pow_of_le_one hq.le (by linarith) hA
  calc
    _ ≤ 264241152*q⁻¹^11*a := hs
    _ ≤ 264241152*q⁻¹^11*q^90 := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 264241152*q^79 := by
      rw [inv_pow,show 90=11+79 by norm_num,pow_add]
      field_simp
    _ ≤ 264241152*(1/2:ℝ)^79 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hq' 79) (by norm_num)
    _ ≤ 1/4 := by norm_num

/-- If the array Jacobian is ε-close to identity in the physical
coordinates, its inverse is quantitatively close in those same
coordinates. No dimension or smallest radius enters. -/
theorem jacobian_inverse_close (J : E≃L[ℝ]E) {ε : ℝ} (hε : 0≤ε) (hs : ε≤1/2)
    (hJ : ‖J.toContinuousLinearMap-ContinuousLinearMap.id ℝ E‖≤ε) :
    ‖J.symm.toContinuousLinearMap‖≤2 ∧
      ‖J.symm.toContinuousLinearMap-ContinuousLinearMap.id ℝ E‖≤2*ε := by
  let R := J.toContinuousLinearMap-ContinuousLinearMap.id ℝ E
  have hEq (x : E) : J.symm x=x-R (J.symm x) := by
    change J.symm x=x-(J (J.symm x)-J.symm x)
    rw [J.apply_symm_apply,sub_sub_cancel]
  have hK : ‖J.symm.toContinuousLinearMap‖≤2 := by
    apply opNorm_le_bound _ (by norm_num)
    intro x
    have hz : ‖J.symm x‖≤‖x‖+ε*‖J.symm x‖ := by
      conv_lhs => rw [hEq]
      exact (norm_sub_le _ _).trans (add_le_add (le_refl _)
        ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))))
    have hz' := mul_le_mul_of_nonneg_right hs (norm_nonneg (J.symm x))
    change ‖J.symm x‖≤2*‖x‖
    linarith only [hz,hz']
  refine ⟨hK,?_⟩
  apply opNorm_le_bound _ (mul_nonneg (by norm_num) hε)
  intro x
  change ‖J.symm x-x‖≤(2*ε)*‖x‖
  have hinv : J.symm x-x= -(R (J.symm x)) := by
    calc
      J.symm x-x = (x-R (J.symm x))-x := congrArg (fun y=>y-x) (hEq x)
      _ = _ := by abel
  rw [hinv,norm_neg]
  calc
    _ ≤ ‖R‖*‖J.symm x‖ := R.le_opNorm _
    _ ≤ ε*(2*‖x‖) := mul_le_mul hJ
      ((J.symm.toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) (norm_nonneg _) hε
    _ = _ := by ring

#print axioms scheduled_quarter
#print axioms jacobian_inverse_close
end
end ColdStartV13.VisitStackInverseUniform
