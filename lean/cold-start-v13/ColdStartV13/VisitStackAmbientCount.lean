import ColdStartV13.ComparisonTableBounds
import ColdStartV13.VisitScheduledAccuracy

namespace ColdStartV13.VisitStackAmbientCount
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitScheduledAccuracy ColdStartV13.Precision
open Finset
noncomputable section

theorem comparison_grid_count {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) :
    (Fintype.card (Clock (s*A)):ℝ)≤8*(q A K)⁻¹ ∧
    (Fintype.card (Cube (s*A)):ℝ)≤8*(q A K)⁻¹ := by
  have hm : K≤M₀ A K := Nat.le_self_pow (by omega) _
  have hn : 1≤Precision.n A K := (show 1≤K by omega).trans
    (hm.trans (Nat.le_self_pow (by decide) _))
  have hQ : (Precision.n A K:ℝ)≤(q A K)⁻¹ := by
    rw [q,inv_inv]
    have hN : (1:ℝ)≤Precision.n A K := by exact_mod_cast hn
    simpa only [pow_one] using pow_le_pow_right₀ hN (show 1≤K by omega)
  have h := card_cube_le (s*A)
  have h₀ : (2^(s*A):ℕ)^4=Precision.n A K := by unfold Precision.n; rw [M₀_dyadic hdy]
  rw [h₀] at h
  have h' : (Fintype.card (Cube (s*A)):ℝ)≤8*(Precision.n A K:ℝ) := by exact_mod_cast h
  have hC := h'.trans (mul_le_mul_of_nonneg_left hQ (by norm_num))
  refine ⟨?_,hC⟩
  apply le_trans _ hC
  have hk : Fintype.card (Clock (s*A))≤Fintype.card (Cube (s*A)) := by
    simp only [Clock,Cube,Axis,Fintype.card_fin,Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact_mod_cast hk

/-- Polynomial-size count of just the actual slots used by H_*:
discrete initial rows, B_c and the single marked time,
and one comparison cube plus input/flow/output for each local block.
Every local block contributes only once. -/
theorem comparison_tape_count {A K s m : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s)
    (hCut : A^2≤K) (hm : m≤K) :
    (Fintype.card (Clock (s*A)):ℝ)+2+(m:ℝ)*((Fintype.card (Cube (s*A)):ℝ)+3)
      ≤21*(q A K)⁻¹^2 := by
  let Q := (q A K)⁻¹
  have hq := (scheduled_row_inputs hA hK hdy hCut).2.1
  have hq' := (scheduled_row_inputs hA hK hdy hCut).2.2.1
  have hQ : 1≤Q := (one_le_inv₀ hq).2 (by linarith)
  have hKQ : (K:ℝ)≤Q := schedule_depth_le_inverse_q hK (by omega)
  have hmQ : (m:ℝ)≤Q := (by exact_mod_cast hm : (m:ℝ)≤K).trans hKQ
  have hg := comparison_grid_count hA hK hdy
  change (Fintype.card (Clock (s*A)):ℝ)+2+(m:ℝ)*((Fintype.card (Cube (s*A)):ℝ)+3)≤21*Q^2
  calc
    _ ≤ 8*Q+2+Q*(8*Q+3) := by
      apply add_le_add (add_le_add hg.1 (le_refl _))
      exact mul_le_mul hmQ (add_le_add hg.2 (le_refl _)) (by positivity) (by linarith)
    _ ≤ _ := by nlinarith only [hQ,mul_nonneg (show 0≤Q-1 by linarith) (show 0≤13*Q+2 by linarith)]

#print axioms comparison_tape_count
end
end ColdStartV13.VisitStackAmbientCount
