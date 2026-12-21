import ColdStartV13.VisitTerminalCenterStep
import ColdStartV13.VisitTerminalCenterBudget
namespace ColdStartV13.VisitTerminalCenterBase
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitTerminalCenterBudget
open scoped NNReal
noncomputable section
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem fst_price : Price (Prod.fst:E×F→E) 1 0 := by
  apply Price.linear (ContinuousLinearMap.fst ℝ E F)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x
  rw [one_mul]; exact le_max_left _ _
theorem snd_price : Price (Prod.snd:E×F→F) 1 0 := by
  apply Price.linear (ContinuousLinearMap.snd ℝ E F)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x
  rw [one_mul]; exact le_max_right _ _
theorem start (P:X→E×E) (φ:E×E→E) (a:ℝ) {B:ℝ≥0} {K:ℕ} (ha:|a|≤1)
    (hS:(B:ℝ)*((K:ℝ)+1)≤1/8) (hp:Price P 1 0) (hf:Price φ B (3*B)) :
    Price (fun x=>(P x).1+a • ((P x).2+φ (P x))) (lg 0) (hs K 0 B) := by
  let S := a • ContinuousLinearMap.id ℝ E
  have hS' : Price S 1 0 := by
    apply Price.linear _; exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
      (by rw [Real.norm_eq_abs]; exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans ha)
  have h₁ : Price (Prod.fst ∘ P) 1 0 := by simpa using (fst_price (E:=E) (F:=E)).comp hp
  have h₂ : Price (Prod.snd ∘ P) 1 0 := by simpa using (snd_price (E:=E) (F:=E)).comp hp
  have h₃ : Price (φ ∘ P) B (3*B) := by simpa using hf.comp hp
  have h := h₁.add (hS'.comp (h₂.add h₃))
  apply h.enlarge
  · apply NNReal.coe_le_coe.mp
    push_cast [lg]
    nlinarith only [hS,mul_nonneg B.coe_nonneg (show 0≤(K:ℝ) by positivity)]
  · apply NNReal.coe_le_coe.mp
    push_cast [hs]
    nlinarith only [B.coe_nonneg,mul_nonneg B.coe_nonneg (sq_nonneg (K:ℝ)),mul_nonneg B.coe_nonneg (show 0≤(K:ℝ) by positivity)]
end
end ColdStartV13.VisitTerminalCenterBase
#print axioms ColdStartV13.VisitTerminalCenterBase.start
