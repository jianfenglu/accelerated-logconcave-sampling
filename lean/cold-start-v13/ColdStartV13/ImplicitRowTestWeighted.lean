import ColdStartV13.ImplicitRowContractions

/-!
# Tested geometry aggregation across rows and slot permutations

Each ordered term may use a different local Hessian test on each row
(e.g. the root output, an affine leaf pushed to the root, or an inner
displacement's reference geometry). Only its weighted squared
Hessian budget is needed. Averaging the exact slot symmetrization
does not increase the constant.
-/

open Finset ColdStartV13.ImplicitRowContractions

namespace ColdStartV13.ImplicitRowTestWeighted

noncomputable section

variable {J C P : Type*} [Fintype J] [Fintype C] [Fintype P]

/-- Move the row sum inside the chosen slot permutation and ordered
composition. Then apply weighted Hessian Cauchy--Schwarz termwise;
the normalized permutation average costs precisely one. -/
theorem weighted_ordered_test_bound (w : J→ℝ) (u : P→ℝ) (b : C→ℝ)
    (T Q : J→P→C→ℝ) {L H : ℝ}
    (hw : ∀ j, 0≤w j) (hu : ∀ σ,0≤u σ) (hu1 : ∑ σ, u σ = 1)
    (hb : ∀ c,0≤b c) (hQ : ∀ j σ c,0≤Q j σ c)
    (hL : 0≤L) (hH : 0≤H) (hW : ∑ j, w j ≤ L)
    (hRow : ∀ σ c, ∑ j, w j*Q j σ c ≤ L*H)
    (hT : ∀ j σ c, T j σ c ≤ b c * Real.sqrt (Q j σ c)) :
    (∑ j, w j * ∑ σ, u σ * ∑ c,T j σ c) ≤ (L*∑ c,b c)*Real.sqrt H := by
  have hswap : (∑ j, w j * ∑ σ, u σ * ∑ c, T j σ c) =
      ∑ σ, u σ * ∑ c, ∑ j, w j*T j σ c := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro σ _
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro j _
    ring
  have htest (σ : P) (c : C) : ∑ j, w j*T j σ c ≤ b c*(L*Real.sqrt H) := by
    calc
      _ ≤ ∑ j, w j*(b c*Real.sqrt (Q j σ c)) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hT j σ c) (hw j)
      _ = b c * ∑ j, w j*Real.sqrt (Q j σ c) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _=>by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (weighted_test_sqrt hw (fun j=>hQ j σ c) hL hH hW (hRow σ c)) (hb c)
  rw [hswap]
  calc
    _ ≤ ∑ σ, u σ * ∑ c, b c*(L*Real.sqrt H) := by
      exact sum_le_sum fun σ _ =>
        mul_le_mul_of_nonneg_left (sum_le_sum fun c _=>htest σ c) (hu σ)
    _ = _ := by rw [← sum_mul,← sum_mul,hu1,one_mul]; ring

/-- Case of a child test already measured in the common reference
geometry. The row Hessian condition reduces to the usual row sum. -/
theorem reference_hessian_budget (w : J→ℝ) {L H : ℝ} (hH : 0≤H)
    (hw : ∑ j, w j ≤ L) : (∑ j,w j*H) ≤ L*H := by
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hw hH

end
end ColdStartV13.ImplicitRowTestWeighted
