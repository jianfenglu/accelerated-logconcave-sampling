import ColdStartV13.VisitStackVaryingPrice
import ColdStartV13.VisitScheduledStackCenter
import ColdStartV13.VisitScheduledAccuracy

namespace ColdStartV13.VisitStackBudget
open ColdStartV13.VisitScheduledAccuracy ColdStartV13.ComparisonTableBounds
open scoped NNReal
noncomputable section

/-- The actual complete depth fits the perturbation budget even after
scaling every ancestor and paying a whole path's first readout size.
The prefactor is a fixed polynomial in q⁻¹, not a product through depth. -/
theorem schedule_stack_small {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K) :
    let q := Precision.q B K
    let a := Precision.a B K
    let D := 3*14680064*q⁻¹^9*a
    ((K:ℝ)+1)*(1+2*(K:ℝ))*D ≤ 1 ∧
      ((K:ℝ)+1)*(1+2*(K:ℝ))*D ≤ 264241152*q⁻¹^11*a := by
  intro q a D
  have hh := scheduled_row_inputs hB hK hdy hCut
  have hq : 0 < q := hh.2.1
  have hq' : q ≤ 1/2 := hh.2.2.1
  have hKi : (K:ℝ) ≤ q⁻¹ := schedule_depth_le_inverse_q hK (by omega)
  have hi : 1 ≤ q⁻¹ := (one_le_inv₀ hq).2 (by linarith)
  have hA : (K:ℝ)+1 ≤ 2*q⁻¹ := by linarith only [hKi,hi]
  have hB' : 1+2*(K:ℝ) ≤ 3*q⁻¹ := by linarith only [hKi,hi]
  have ha : 0 < a := Precision.a_pos (by omega)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hPrice : ((K:ℝ)+1)*(1+2*(K:ℝ))*D ≤ 264241152*q⁻¹^11*a := by
    calc
      _ ≤ (2*q⁻¹)*(3*q⁻¹)*D :=
        mul_le_mul_of_nonneg_right (mul_le_mul hA hB' (by positivity) (by positivity)) hD
      _ = _ := by dsimp only [D]; ring
  refine ⟨hPrice.trans ?_,hPrice⟩
  have hpow : a ≤ q^90 := by
    change q^B ≤ q^90
    exact pow_le_pow_of_le_one hq.le (by linarith) hB
  calc
    _ ≤ 264241152*q⁻¹^11*q^90 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 264241152*q^79 := by
      rw [inv_pow,show 90=11+79 by norm_num,pow_add]
      field_simp
    _ ≤ 264241152*(1/2:ℝ)^79 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hq' 79) (by norm_num)
    _ ≤ 1 := by norm_num

#print axioms schedule_stack_small
end
end ColdStartV13.VisitStackBudget
