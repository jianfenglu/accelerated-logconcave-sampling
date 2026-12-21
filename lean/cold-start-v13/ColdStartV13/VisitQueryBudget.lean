import ColdStartV13.VisitController
import ColdStartV13.RunCost

/-!
# Pathwise gradient count for the generated §5 calls

The inputs to each traversal may be chosen adaptively. The last traversal
runs the decoder prefix, not a complete physical impulse. This bound
does not charge (or implement) scalar work outside the gradient oracle.
-/

namespace ColdStartV13.VisitQueryBudget

open Finset Precision VisitController

noncomputable section

variable {A K s d : ℕ} {u κ : ℝ}

def generatedCount (A K s : ℕ) (κ : ℝ) (gradient : Vec d → Vec d)
    (X Z : Fin (steps A K s κ+1) → Vec d)
    (noise : Fin (steps A K s κ+1) → Noise (s*A) d) : ℕ :=
  ∑ i, if i.val = steps A K s κ then
    (decodeTraverse (q A K) (bits A K s) (K/2-1)
      (X i) (Z i) gradient (noise i)).trace.gradientCount
    else
    (physicalTraverse (q A K) (bits A K s) (K/2-1)
      (X i) (Z i) gradient (noise i)).trace.gradientCount

theorem generatedCount_bound (hs : s = depthExponent A u) (h : K = 2^s)
    (hk : 16 ≤ K) (ha : 1 ≤ A) (hκ : 1 ≤ κ) (gradient : Vec d → Vec d)
    (X Z : Fin (steps A K s κ+1) → Vec d)
    (noise : Fin (steps A K s κ+1) → Noise (s*A) d) :
    (generatedCount A K s κ gradient X Z noise : ℝ) ≤ allowance A u κ := by
  have hH : K/2-1+1 = K/2 := by omega
  have hn : 0 < n A K := by unfold n M₀; positivity
  have hf : VisitCost.fan (2^(s*A)) (K/2)^(K/2) ≤ (n A K)^K := by
    rw [← M₀_dyadic h]
    exact (VisitCost.fan_pow_le (by omega) (Nat.mod_eq_zero_of_dvd (four_dvd hk h)) ha).trans
      (Nat.pow_le_pow_right hn (by omega))
  have hg (i : Fin (steps A K s κ+1)) : (
      if i.val = steps A K s κ then
        (decodeTraverse (q A K) (bits A K s) (K/2-1)
          (X i) (Z i) gradient (noise i)).trace.gradientCount
      else
        (physicalTraverse (q A K) (bits A K s) (K/2-1)
          (X i) (Z i) gradient (noise i)).trace.gradientCount) ≤ (n A K)^K := by
    split
    · have hh := decoder_gradient_count (k := K/2-1)
        (q A K) (bits A K s) (X i) (Z i) gradient (noise i)
      rw [hH] at hh
      exact hh.trans ((Nat.pow_le_pow_right (by unfold VisitCost.fan; omega) (by omega)).trans hf)
    · have hh := physical_gradient_count (k := K/2-1)
        (q A K) (bits A K s) (X i) (Z i) gradient (noise i)
      rw [hH] at hh
      exact hh.trans hf
  have hN : generatedCount A K s κ gradient X Z noise ≤ (steps A K s κ+1)*(n A K)^K := by
    unfold generatedCount
    convert (Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => hg i)) using 1
    simp
  have hR : (generatedCount A K s κ gradient X Z noise : ℝ) ≤
      ((steps A K s κ+1:ℕ):ℝ) * Q A K := by unfold Q; exact_mod_cast hN
  exact hR.trans (allowance_bound hs h hk ha hκ)

end
end ColdStartV13.VisitQueryBudget
