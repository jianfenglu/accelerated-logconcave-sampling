import ColdStartV13.V0106PaidPairDrop
import ColdStartV13.Precision
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ColdStartV13.V0106BudgetArithmetic
open Real Precision V0106PaidPairDrop
noncomputable section

theorem xi {A k : ℕ} (hk : 1≤k) {κ : ℝ} (hκ : 1≤κ) :
    ξ A k κ≤sqrt (a A k) := by
  have ha := a_pos (A:=A) hk
  have h₁ : 1≤κ+a A k := by linarith
  have hd : 0<κ+a A k := by linarith
  have hm : m A k κ≤a A k := by
    unfold m
    exact (div_le_iff₀ hd).2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ ha.le)
  unfold ξ
  calc
    _ ≤ (1/32:ℝ)*sqrt (a A k) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm) (by norm_num)
    _ ≤ _ := mul_le_of_le_one_left (sqrt_nonneg _) (by norm_num)

/-- An ordinary-real consequence of the literal finite ENNReal bills.
The seed's 6000aI and both pressure terms fit the same real tariff;
no division by T or by a zero component. -/
theorem combine {clock q α a θ M I K ε A H Q F : ℝ}
    (hc : 0≤clock) (hq : 0≤q) (ha : 0≤a) (ha1 : a≤1) (ht : 0≤θ) (ht1 : θ≤sqrt a)
    (hM : 0≤M) (hI : 0≤I) (hK : 0≤K)
    (hfit : (clock+2*q+6000)*sqrt a≤tariff α)
    (hag : A-H≤Q+clock*sqrt a*(M+θ*K+ε^2)+6000*a*I)
    (hp : F≤q*(θ^2*K+a*(M+θ*K+ε^2))) :
    let T := M+I+θ*K+ε^2
    A-H≤Q+tariff α*T ∧ F≤tariff α*T := by
  let X := M+θ*K+ε^2
  let T := M+I+θ*K+ε^2
  have hX : 0≤X := by dsimp [X];positivity
  have hT : 0≤T := by dsimp [T];positivity
  have hXT : X≤T := by dsimp [X,T];linarith
  have hIT : I≤T := by dsimp [T];linarith only [hM,mul_nonneg ht hK,sq_nonneg ε]
  have hz : θ*K≤T := by dsimp [T];linarith only [hM,hI,sq_nonneg ε]
  have hsa : a≤sqrt a := (le_sqrt ha ha).2 (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha1)])
  have hta := mul_le_mul_of_nonneg_right hsa hI
  have hgt := mul_le_mul_of_nonneg_left hIT (sqrt_nonneg a)
  have hct := mul_le_mul_of_nonneg_left hXT (mul_nonneg hc (sqrt_nonneg a))
  have hfb := mul_le_mul_of_nonneg_right hfit hT
  have hqT := mul_nonneg (mul_nonneg hq (sqrt_nonneg a)) hT
  have hcT := mul_nonneg (mul_nonneg hc (sqrt_nonneg a)) hT
  have hST := mul_nonneg (sqrt_nonneg a) hT
  have hh := mul_le_mul ht1 hz (mul_nonneg ht hK) (sqrt_nonneg a)
  have hv := mul_le_mul hsa hXT hX (sqrt_nonneg a)
  have hqbig := mul_le_mul_of_nonneg_left (add_le_add hh hv) hq
  change A-H≤Q+clock*sqrt a*X+6000*a*I at hag
  change F≤q*(θ^2*K+a*X) at hp
  change A-H≤Q+tariff α*T ∧ F≤tariff α*T
  constructor <;> nlinarith only [hag,hp,hta,hgt,hct,hfb,hqT,hcT,hST,hqbig]

end
end ColdStartV13.V0106BudgetArithmetic
#assert_standard_axioms ColdStartV13.V0106BudgetArithmetic.combine
