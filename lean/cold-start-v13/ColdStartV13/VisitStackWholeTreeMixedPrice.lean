import ColdStartV13.VisitStackScheduleNativeProbe

namespace ColdStartV13.VisitStackWholeTreeMixedPrice
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackScheduledRoutedBudget
open ColdStartV13.VisitStackScheduleNativeProbe
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Keep the actual O(q⁻¹¹ a) smallness rather than prematurely
replacing it by a quarter, so a whole tree of rows may be added. -/
theorem actual {A K s n : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s)
    (hCut : A^2≤K) (hn : n≤K) (R : Radii n) (P : Program E n)
    (hw : weightsOk (scaled R P)) (hs : smallBlocks (rowPrice A K hK) (scaled R P))
    (hm : mixedBlocks (rowPrice A K hK) R P) :
    let B : NNReal := ⟨264241152*(Precision.q A K)⁻¹^11*Precision.a A K,by
      have hq : 0<Precision.q A K := Precision.q_pos (by omega)
      have ha : 0<Precision.a A K := Precision.a_pos (by omega)
      positivity⟩
    LipschitzWith B (mixedDisp R P) := by
  intro B
  let Q := rowPrice A K hK
  let T : NNReal := Q*(2*(2+2*(K:NNReal)))
  have hBound : (T:ℝ)≤1/4 ∧ (T:ℝ)≤(B:ℝ) := by
    have hTval : (T:ℝ)=(Q:ℝ)*(2*(2+2*(K:ℝ))) := by
      simp only [T,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,NNReal.coe_natCast]
    rw [hTval]
    exact (actual_budget hA hK hdy hCut hn).2
  have hT : T≤1 := NNReal.coe_le_coe.mp (hBound.1.trans (by norm_num))
  have hQT : Q≤T := by
    change Q≤Q*(2*(2+2*(K:NNReal)))
    have hZ : 1≤2*(2+2*(K:NNReal)) := by
      exact_mod_cast (show (1:ℝ)≤2*(2+2*(K:ℝ)) by
        linarith [show (0:ℝ)≤K by positivity])
    exact le_mul_of_one_le_right zero_le hZ
  have hd := uniform_mixed R P hn hw hs hm hT hQT (le_refl T)
  exact hd.weaken (NNReal.coe_le_coe.mp hBound.2)

end
end ColdStartV13.VisitStackWholeTreeMixedPrice
#print axioms ColdStartV13.VisitStackWholeTreeMixedPrice.actual
