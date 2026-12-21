import ColdStartV13.InitialBlockCoordinates

/-! The numerical schedule gives actual smallness for the endpoint
coordinate, not merely contraction of the internal fixed point. -/
namespace ColdStartV13.ScheduledInitialCoordinates
open ColdStartV13.InitialBlockCoordinates ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonTableTree ColdStartV13.Precision ColdStartV13.VisitGrid
open scoped NNReal BigOperators
noncomputable section

theorem scheduled_root_residual_constants {A K s : ℕ} (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hCut : A^2≤K) :
    a A K*rowBound (s*A) (q A K) ≤ 7/8 ∧ a A K ≤ 1/16 := by
  obtain ⟨hp,hq,hqHalf,_,_,_,_⟩ := scheduled_row_inputs hA hK hdy hCut
  have hcard : (Fintype.card (Cube (s*A)):ℝ) ≤ 8*(Precision.n A K:ℝ) := by
    have h := card_cube_le (s*A)
    have he : (2^(s*A):ℕ)^4 = Precision.n A K := by unfold Precision.n; rw [M₀_dyadic hdy]
    rw [he] at h
    exact_mod_cast h
  have hnq : (Precision.n A K:ℝ) ≤ (q A K)⁻¹ := by
    change (Precision.n A K:ℝ) ≤ (((Precision.n A K : ℝ)^K)⁻¹)⁻¹
    rw [inv_inv]
    have h1 : (1:ℝ) ≤ Precision.n A K :=
      by exact_mod_cast (show 1 ≤ Precision.n A K by unfold Precision.n M₀; exact Nat.one_le_pow 4 (K^A) (Nat.one_le_pow A K (by omega)))
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ K by omega)
  constructor
  · calc
      _ ≤ (q A K)^A * ((8*(q A K)⁻¹)*(112/(q A K)^4)) := by
        change (q A K)^A * ((Fintype.card (Cube (s*A)):ℝ)*(112/(q A K)^4)) ≤ _
        gcongr
        exact hcard.trans (mul_le_mul_of_nonneg_left hnq (by norm_num))
      _ = 896*(q A K)^(A-5) := by
        have hpow : (q A K)^A = (q A K)^(A-5)*(q A K)^5 := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        field_simp [hq.ne']; ring
      _ ≤ 896*(1/2:ℝ)^10 := by
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hq.le (by linarith)
          (show 10 ≤ A-5 by omega)).trans (pow_le_pow_left₀ hq.le hqHalf _)) (by norm_num)
      _ = 7/8 := by norm_num
  · change (q A K)^A ≤ _
    exact ((pow_le_pow_of_le_one hq.le (by linarith) (show 4≤A by omega)).trans
      (pow_le_pow_left₀ hq.le hqHalf 4)).trans (by norm_num)

theorem scheduled_initialBlock_small {A K s : ℕ} {E : Type*} [NormedAddCommGroup E]
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    (f : ℝ→E→E)
    (hf : ∀ {r}, 0<r → r≤1 → LipschitzWith (⟨a A K,(a_pos (by omega)).le⟩:NNReal) (f r)) :
    let F := scheduledFrame hA hK hdy hCut f hf
    F.lip*(1-F.lip*F.rootBound)⁻¹ < 1 := by
  intro F
  obtain ⟨hAB,hA0⟩ := scheduled_root_residual_constants hA hK hdy hCut
  have hBoth : (F.lip:ℝ) = a A K ∧ (F.rootBound:ℝ) = rowBound (s*A) (q A K) := by
    unfold F scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    exact ⟨rfl,rfl⟩
  obtain ⟨hLip,hBd⟩ := hBoth
  apply NNReal.coe_lt_coe.mp
  rw [NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_sub F.root_contract.le,NNReal.coe_mul,
    NNReal.coe_one,hLip,hBd]
  have hD : 0<1-a A K*rowBound (s*A) (q A K) := by linarith
  rw [← div_eq_mul_inv,div_lt_iff₀ hD]
  linarith only [hAB,hA0]

end
end ColdStartV13.ScheduledInitialCoordinates

