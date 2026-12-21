import ColdStartV13.VisitStackBudget

namespace ColdStartV13.VisitStackWholeTreeSmallBudget
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
noncomputable section

/-- The radius-normalized per-row perturbation remains small on an
entire tagged tree. The extra O(q⁻¹) multiplicity is absorbed using
a=q^A and the original A≥90, never a reciprocal minimum radius. -/
theorem actual {A K s m : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K) :
    let q₀ := Precision.q A K
    let a := Precision.a A K
    let B := 264241152*q₀⁻¹^11*a
    (m:ℝ)≤q₀⁻¹→ ((m:ℝ)+1)*B≤528482304*q₀⁻¹^12*a ∧ ((m:ℝ)+1)*B≤1/4 := by
  intro q₀ a B hm
  have hq : 0<q₀ := (scheduled_row_inputs hA hK hdy hCut).2.1
  have hq' : q₀≤1/2 := (scheduled_row_inputs hA hK hdy hCut).2.2.1
  have hi : 1≤q₀⁻¹ := (one_le_inv₀ hq).2 (hq'.trans (by norm_num))
  have ha : 0<a := Precision.a_pos (by omega)
  have hB : 0≤B := by dsimp only [B];positivity
  have hM : (m:ℝ)+1≤2*q₀⁻¹ := by linarith only [hm,hi]
  have hPrice : ((m:ℝ)+1)*B≤528482304*q₀⁻¹^12*a :=
    (mul_le_mul_of_nonneg_right hM hB).trans_eq (by dsimp only [B];ring)
  refine ⟨hPrice,hPrice.trans ?_⟩
  have hPow : a≤q₀^90 := by
    change q₀^A≤q₀^90
    exact pow_le_pow_of_le_one hq.le (hq'.trans (by norm_num)) hA
  calc
    _ ≤ 528482304*q₀⁻¹^12*q₀^90 := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = 528482304*q₀^78 := by
      rw [inv_pow,show 90=12+78 by norm_num,pow_add]
      field_simp
    _ ≤ 528482304*(1/2:ℝ)^78 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hq' 78) (by norm_num)
    _ ≤ (1/4:ℝ) := by norm_num

end
end ColdStartV13.VisitStackWholeTreeSmallBudget
#print axioms ColdStartV13.VisitStackWholeTreeSmallBudget.actual
