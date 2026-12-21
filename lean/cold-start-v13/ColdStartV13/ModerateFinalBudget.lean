import ColdStartV13.Precision
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Numerical closure of the manuscript's moderate-branch error budget

The real powers only appear here, in the inequalities proving the
chosen dyadic schedule small enough.
-/

namespace ColdStartV13.ModerateFinalBudget

open Real
open ColdStartV13.Precision

noncomputable section

theorem small_growth_inverse_sqrt {e N R : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (h : N+R ≤ e^(-(1/16:ℝ))) : N+R ≤ (√e)⁻¹ := by
  refine h.trans ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg he.le]
  exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)

/-- Once the two source moment factors N and R satisfy (small-growth),
the accumulated physical error and the terminal decoder bias are both
O(√ε₀), with explicit constants. -/
theorem numerical_transfer {e N R B C : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (hN : 0 ≤ N) (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsmall : N+R ≤ e^(-(1/16:ℝ))) :
    √e + N*e^2*(1+B*R)+C*e*R ≤ (2+B+C)*√e := by
  let w := √e
  have wp : 0 < w := Real.sqrt_pos.2 he
  have w1 : w ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt he₁
  have e_eq : w^2 = e := Real.sq_sqrt he.le
  have hg : N+R ≤ w⁻¹ := small_growth_inverse_sqrt he he₁ hsmall
  have hN' : N ≤ w⁻¹ := by linarith only [hg,hR]
  have hR' : R ≤ w⁻¹ := by linarith only [hg,hN]
  have hw0 : 0 ≤ w := wp.le
  have hwI : 0 ≤ w⁻¹ := by positivity
  have h1 : N*e^2 ≤ w := by
    calc
      _ ≤ w⁻¹*e^2 := mul_le_mul_of_nonneg_right hN' (sq_nonneg _)
      _ = w^3 := by rw [← e_eq]; field_simp
      _ ≤ w := by nlinarith [mul_nonneg hw0 (sub_nonneg.mpr w1),
        mul_nonneg hw0 (mul_nonneg hw0 (sub_nonneg.mpr w1))]
  have h2 : N*e^2*(B*R) ≤ B*w := by
    calc
      _ ≤ (w⁻¹*e^2)*(B*w⁻¹) := mul_le_mul
        (mul_le_mul_of_nonneg_right hN' (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hR' hB) (by positivity) (by positivity)
      _ = B*w^2 := by rw [← e_eq]; field_simp
      _ ≤ B*w := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hw0 (sub_nonneg.mpr w1)]) hB
  have h3 : C*e*R ≤ C*w := by
    calc
      _ ≤ C*e*w⁻¹ := mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = _ := by rw [← e_eq]; field_simp
  change w+N*e^2*(1+B*R)+C*e*R ≤ (2+B+C)*w
  rw [mul_add,mul_one]
  nlinarith only [h1,h2,h3]

theorem chosen_epsilon_compensates {A K d j : ℕ} {ε C : ℝ} (hε : 0 < ε)
    (hK : 1 ≤ K) (hf : 4 ∣ K) (hfit : size d ε ≤ W K)
    (hA : 2*(j+1) ≤ A) (hC : 0 ≤ C) (hCj : C ≤ (16:ℝ)^j) :
    C*√(ε₀ A K) ≤ ε := by
  let u := size d ε
  have h₁ : 16 ≤ u := le_max_right _ _
  have hu : 0 < u := by linarith
  have hu₁ : 1 ≤ u := by linarith
  have hw : 1 ≤ W K := hu₁.trans hfit
  have he := ε₀_pos (A:=A) hK
  have hbig : u^(2*(j+1)) ≤ (ε₀ A K)⁻¹ := by
    rw [inv_ε₀ hf]
    exact (pow_le_pow_left₀ hu.le hfit _).trans (pow_le_pow_right₀ hw hA)
  have hes : ε₀ A K ≤ ((u^(j+1))⁻¹)^2 := by
    have hh := inv_anti₀ (pow_pos hu _) hbig
    rw [inv_inv,show 2*(j+1) = (j+1)*2 by omega,pow_mul] at hh
    rw [inv_pow]
    exact hh
  have hs := Real.sqrt_le_sqrt hes
  rw [Real.sqrt_sq (by positivity : 0 ≤ (u^(j+1))⁻¹)] at hs
  have hCu : C ≤ u^j := hCj.trans (pow_le_pow_left₀ (by norm_num) h₁ _)
  have huε : ε⁻¹ ≤ u := (le_max_right _ _).trans (le_max_left _ _)
  calc
    _ ≤ C*(u^(j+1))⁻¹ := mul_le_mul_of_nonneg_left hs hC
    _ ≤ u^j*(u^(j+1))⁻¹ := mul_le_mul_of_nonneg_right hCu (by positivity)
    _ = u⁻¹ := by rw [pow_succ]; field_simp
    _ ≤ ε := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hε) huε

end
end ColdStartV13.ModerateFinalBudget
