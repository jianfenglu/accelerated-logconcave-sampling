import ColdStartV13.Precision
import ColdStartV13.StandardAxiomAudit

/-! Single universal choice of the original schedule A absorbs both the
precision-bracket polynomial (against α) and the local q-polynomial
(against √a/α). No label-dependent scale is invented. -/
namespace ColdStartV13.V0106Scale
open Real ColdStartV13.Precision
noncomputable section

def alpha (A K : ℕ) : ℝ := ((K:ℝ)^A)⁻¹

theorem alpha_native (A s : ℕ) : alpha A (2^s)=((2:ℝ)^(s*A))⁻¹ := by
  unfold alpha
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul]

private theorem rates {A K s : ℕ} (hk : 16≤K) (h : K=2^s) (hA : A^2≤K) (ha : 1≤A) :
    let k := (K:ℝ)
    let α := alpha A K
    0<α ∧ α≤1/k ∧ 0<q A K ∧ q A K≤α ∧ 1+(bits A K s : ℝ)≤k^4 := by
  intro k α
  have hk₁ : 1≤k := by dsimp only [k];exact_mod_cast (show 1≤K by omega)
  have hk₂ : 2≤k := by dsimp only [k];exact_mod_cast (show 2≤K by omega)
  have hkP : 0<k := by linarith
  have haP : 0<k^A := pow_pos hkP _
  have hka : k≤k^A := (pow_one k).symm.trans_le (pow_le_pow_right₀ hk₁ ha)
  have hα : 0<α := inv_pos.mpr haP
  have hα₁ : α≤1/k := by
    change (k^A)⁻¹≤1/k
    simpa only [one_div] using inv_anti₀ hkP hka
  have hq := q_pos (A:=A) (by omega : 1≤K)
  have hq' : q A K≤α := by
    change (((n A K:ℕ):ℝ)^K)⁻¹ ≤ (k^A)⁻¹
    apply inv_anti₀ haP
    have h₁ : 1≤k^A := one_le_pow₀ hk₁
    have h₂ : k^A≤(k^A)^4 := (pow_one _).symm.trans_le (pow_le_pow_right₀ h₁ (by decide : 1≤4))
    have h₃ : 1≤(k^A)^4 := one_le_pow₀ h₁
    have h₄ : (k^A)^4≤((k^A)^4)^K :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ h₃ (by omega : 1≤K))
    simpa only [n,M₀,Nat.cast_pow,k] using h₂.trans h₄
  have hL : (bits A K s:ℝ)≤k^3 := by dsimp only [k];exact_mod_cast bits_le hk h hA
  have h₁ : 1≤k^3 := one_le_pow₀ hk₁
  have hstep := mul_le_mul_of_nonneg_left hk₂ (pow_nonneg hkP.le 3)
  exact ⟨hα,hα₁,hq,hq',by rw [pow_succ k 3];nlinarith only [hL,h₁,hstep]⟩

/-- Coefficients may be arbitrary nonnegative real constants and powers;
the selected threshold is uniform in dimension, ε, κ and all histories. -/
theorem shrink (C D δ : ℝ) (hC : 0≤C) (hD : 0≤D) (hd : 0<δ) (u v : ℕ) :
    ∃ N : ℕ, ∀ {A K s : ℕ}, N≤A → 16≤K → K=2^s → A^2≤K →
      alpha A K*(C*(1+(bits A K s:ℝ))^u)≤δ ∧
      (D*((q A K)⁻¹)^v)*sqrt (a A K)≤δ*alpha A K := by
  obtain ⟨k₀,hk₀⟩ := exists_nat_ge ((C+D)/δ)
  refine ⟨max k₀ (max (4*u+1) (2*(v+2))),?_⟩
  intro A K s hn hk hdy hcut
  have ha : 1≤A := by omega
  have hku : 4*u+1≤A := by omega
  have hkv : 2*(v+2)≤A := by omega
  have hkA : A≤K := by
    have h : A≤A^2 := (pow_one A).symm.trans_le (Nat.pow_le_pow_right (by omega) (by decide : 1≤2))
    exact h.trans hcut
  let k : ℝ := K
  let α := alpha A K
  let z := q A K
  have hk₁ : 1≤k := by dsimp only [k];exact_mod_cast (show 1≤K by omega)
  have hkP : 0<k := by linarith
  have hN : k₀≤K := by omega
  have hCD : C+D≤δ*k := by
    have hz := hk₀.trans (show (k₀:ℝ)≤k by dsimp only [k];exact_mod_cast hN)
    simpa only [mul_comm k] using (div_le_iff₀ hd).1 hz
  obtain ⟨hα,hαk,hz,hzα,hL⟩ := rates hk hdy hcut ha
  have hα₁ : α≤1 := hαk.trans ((div_le_one hkP).2 hk₁)
  have hz1 : z≤1 := hzα.trans hα₁
  have hω : C≤δ*k := by linarith
  have hω' : D≤δ*k := by linarith
  constructor
  · have he : k*(1+(bits A K s:ℝ))^u≤k^A := by
      calc
        _ ≤ k*(k^4)^u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL _) hkP.le
        _ = k^(4*u+1) := by rw [←pow_mul,pow_succ];ring
        _ ≤ k^A := pow_le_pow_right₀ hk₁ hku
    have hαkA : α*k^A=1 := inv_mul_cancel₀ (pow_ne_zero _ hkP.ne')
    calc
      _ ≤ α*((δ*k)*(1+(bits A K s:ℝ))^u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hω (by positivity)) hα.le
      _ = (δ*α)*(k*(1+(bits A K s:ℝ))^u) := by ring
      _ ≤ (δ*α)*k^A := mul_le_mul_of_nonneg_left he (mul_nonneg hd.le hα.le)
      _ = δ := by rw [mul_assoc,hαkA,mul_one]
  · have hs : sqrt (a A K)≤z^(v+2) := by
      apply (sqrt_le_iff).2 ⟨pow_nonneg hz.le _,?_⟩
      change z^A≤(z^(v+2))^2
      rw [←pow_mul]
      exact pow_le_pow_of_le_one hz.le hz1 (by omega)
    have hcancel : z⁻¹^v*z^(v+2)=z^2 := by
      rw [pow_add,inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hz.ne'),one_mul]
    have hkz : k*z≤1 := by
      have h : z≤1/k := hzα.trans hαk
      simpa only [mul_comm z] using (le_div_iff₀ hkP).1 h
    calc
      _ ≤ (D*z⁻¹^v)*z^(v+2) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = D*z^2 := by rw [mul_assoc,hcancel]
      _ ≤ (δ*k)*z^2 := mul_le_mul_of_nonneg_right hω' (sq_nonneg _)
      _ = (δ*z)*(k*z) := by ring
      _ ≤ (δ*z)*1 := mul_le_mul_of_nonneg_left hkz (mul_nonneg hd.le hz.le)
      _ ≤ _ := by rw [mul_one];exact mul_le_mul_of_nonneg_left hzα hd.le

end
end ColdStartV13.V0106Scale
#assert_standard_axioms ColdStartV13.V0106Scale.shrink
