import ColdStartV13.RunCost

/-!
# The manuscript's condition-number split

For the large branch `u^128 < κ`, every expression of size
`C u^p (1 + log κ)` with `p ≤ 32` is bounded by `4 C √κ`.
The logarithms and the nested square roots in this proof are not
instructions executed by the branch controller.
-/

namespace ColdStartV13.ConditionSplitAbsorption

open Real
open ColdStartV13.Precision

noncomputable section

/-- The absolute power chosen for the original large-condition branch. -/
def thresholdPower : ℕ := 128

theorem quartic_root_cmp {u κ : ℝ} (hu : 1 ≤ u) (hlarge : u^thresholdPower < κ) :
    u^32 ≤ √(√κ) := by
  have hu0 : 0 ≤ u := by linarith
  have hκ : 0 ≤ κ := (pow_nonneg hu0 thresholdPower).trans hlarge.le
  have h := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlarge.le)
  convert h using 1
  calc
    u^32 = √((u^32)^2) := (Real.sqrt_sq (pow_nonneg hu0 32)).symm
    _ = √(√(((u^32)^2)^2)) := by rw [Real.sqrt_sq (sq_nonneg (u^32))]
    _ = √(√(u^thresholdPower)) := by rw [← pow_mul,← pow_mul]; rfl

theorem one_add_log_le_fourth {κ : ℝ} (hκ : 1 ≤ κ) :
    1+log κ ≤ 4*√(√κ) := by
  have hκ0 : 0 ≤ κ := by linarith
  have he : 1 ≤ √(√κ) := by
    have h := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hκ)
    simpa only [Real.sqrt_one] using h
  have hs := Real.log_le_sub_one_of_pos (show 0 < √(√κ) by linarith)
  rw [Real.log_sqrt (Real.sqrt_nonneg κ),Real.log_sqrt hκ0] at hs
  linarith

theorem polynomial_absorbed {u κ C : ℝ} (hu : 1 ≤ u) (hκ : 1 ≤ κ)
    (hC : 0 ≤ C) (hlarge : u^thresholdPower < κ) {p : ℕ} (hp : p ≤ 32) :
    C*u^p*(1+log κ) ≤ 4*C*√κ := by
  have h₁ := (pow_le_pow_right₀ hu hp).trans (quartic_root_cmp hu hlarge)
  have h₂ := one_add_log_le_fourth hκ
  have ht : 0 ≤ 1+log κ := by linarith only [Real.log_nonneg hκ]
  calc
    _ ≤ (C*√(√κ))*(4*√(√κ)) := mul_le_mul
      (mul_le_mul_of_nonneg_left h₁ hC) h₂ ht (by positivity)
    _ = 4*C*(√(√κ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Real.sqrt_nonneg κ)]

theorem sqrt_le_allowance (A : ℕ) {u κ : ℝ} :
    √κ ≤ allowance A u κ := by
  have hC : 0 ≤ coefficient A := by unfold coefficient; positivity
  have h₁ : 1 ≤ exp (coefficient A*(2*(A:ℝ)^2)^2) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : 1 ≤ exp (4*coefficient A*√(log u*log (log u))) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have h₀ : 0 ≤ √κ := by positivity
  unfold allowance
  calc
    √κ = 1*√κ*1 := by ring
    _ ≤ (66*exp (coefficient A*(2*(A:ℝ)^2)^2))*√κ *
      exp (4*coefficient A*√(log u*log (log u))) := by
      have h' : (1:ℝ) ≤ 66*exp (coefficient A*(2*(A:ℝ)^2)^2) := by
        have h'' := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 66)
        linarith only [h'']
      exact mul_le_mul (mul_le_mul_of_nonneg_right h' h₀) h₂ (by norm_num) (by positivity)

end
end ColdStartV13.ConditionSplitAbsorption
