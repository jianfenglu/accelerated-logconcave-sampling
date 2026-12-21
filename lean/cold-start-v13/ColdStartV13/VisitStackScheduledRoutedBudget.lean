import ColdStartV13.VisitActualScaledStackLipschitz
import ColdStartV13.VisitStackRoutedSmall

namespace ColdStartV13.VisitStackScheduledRoutedBudget
open ColdStartV13.VisitStackInverseUniform
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
noncomputable section
open scoped NNReal

/-- The actual q-based constants absorb the read routing, and can
also be used unchanged for the simultaneous mixed-output bound. -/
theorem actual_budget {A K s n : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s)
    (hCut : A^2≤K) (hn : n≤K) :
    let q := Precision.q A K
    let a := Precision.a A K
    let B := 3 * 14680064 * q⁻¹^9 * a
    B*(2+2*(n:ℝ))≤1/4 ∧ B*(2*(2+2*(K:ℝ)))≤1/4 ∧
      B*(2*(2+2*(K:ℝ)))≤264241152*q⁻¹^11*a := by
  intro q a B
  have hQ : 0<q := (scheduled_row_inputs hA hK hdy hCut).2.1
  have hA' : 0<a := Precision.a_pos (by omega)
  have hB : 0≤B := by dsimp [B]; positivity
  have hn' : (n:ℝ)≤K := by exact_mod_cast hn
  have hk' : (16:ℝ)≤K := by exact_mod_cast hK
  have hW : 2*(2+2*(K:ℝ))≤((K:ℝ)+1)*(1+2*(K:ℝ)) := by
    nlinarith only [hk',mul_nonneg (show 0≤(K:ℝ)+1 by positivity)
      (show 0≤2*(K:ℝ)-3 by linarith)]
  have hZ : B*(2*(2+2*(K:ℝ)))≤((K:ℝ)+1)*(1+2*(K:ℝ))*B := by
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_right hW hB
  have hQuarter : B*(2*(2+2*(K:ℝ)))≤1/4 :=
    hZ.trans (scheduled_quarter hA hK hdy hCut)
  refine ⟨?_,hQuarter,hZ.trans (ColdStartV13.VisitStackBudget.schedule_stack_small hA hK hdy hCut).2⟩
  exact (mul_le_mul_of_nonneg_left (by linarith only [hn',hk']) hB).trans hQuarter

#print axioms actual_budget
end
end ColdStartV13.VisitStackScheduledRoutedBudget
