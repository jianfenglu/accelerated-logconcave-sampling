import ColdStartV13.ModerateFinalBudget
import ColdStartV13.Lyapunov

/-!
# The terminal numerical part of the comparison kinetic proof

These bounds do not assert that the comparison laws obey the one-step
energy recurrence or that this energy dominates their actual relative
entropy. Both are separate inputs.
-/
namespace ColdStartV13.ModerateTerminalEnergy

open Real
open ColdStartV13.Precision
open ColdStartV13.ModerateFinalBudget

noncomputable section

private theorem quarter_power_inverse {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) :
    e^(-(1/16:ℝ)) ≤ (√(√e))⁻¹ := by
  rw [Real.sqrt_eq_rpow (√e), Real.sqrt_eq_rpow e,
    ← Real.rpow_mul he.le, ← Real.rpow_neg he.le]
  norm_num
  exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)

private theorem inv_sqrt_sqrt_sq {e : ℝ} :
    ((√(√e))⁻¹)^2 = (√e)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg e)]

theorem terminal_of_growth {e θ M B : ℝ} {N : ℕ} {V : ℕ → ℝ}
    (he : 0 < e) (he₁ : e ≤ 1) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hV₀ : 0 ≤ V 0) (hVmax : V 0 ≤ B*M)
    (hstep : ∀ n, V (n+1) ≤ (1-θ/131072)*V n + 2*e^2)
    (hgoal : Real.exp (-(N : ℝ)*(θ/131072)) ≤ e^2)
    (hInv : θ⁻¹ ≤ (N:ℝ))
    (hsmall : (N:ℝ)+√M ≤ e^(-(1/16:ℝ))) :
    V N ≤ (B+262144)*e*√e := by
  let w := √e
  have hw : 0 < w := Real.sqrt_pos.2 he
  have hew : w^2 = e := Real.sq_sqrt he.le
  have hN : θ⁻¹ ≤ w⁻¹ := hInv.trans (by
    have hg := small_growth_inverse_sqrt he he₁ hsmall
    linarith only [hg, Real.sqrt_nonneg M])
  have hR : √M ≤ (√w)⁻¹ := by
    have hg := hsmall.trans (quarter_power_inverse he he₁)
    have hn : 0 ≤ (N:ℝ) := by positivity
    linarith only [hg,hn]
  have hM' : M ≤ w⁻¹ := by
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg M) hR 2
    rw [Real.sq_sqrt hM, inv_sqrt_sqrt_sq] at h2
    exact h2
  have hRec := ColdStartV13.Lyapunov.iterate
    (V:=V) (rate:=θ/131072) (noise:=2*e^2)
    (by positivity) (by linarith only [hθ₁]) (by positivity) hV₀ hstep N
  have hmain : Real.exp (-(N : ℝ)*(θ/131072)) * V 0 ≤ B*e*w := by
    calc
      _ ≤ e^2*(B*M) := mul_le_mul hgoal hVmax hV₀ (by positivity)
      _ ≤ e^2*(B*w⁻¹) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hM' hB) (by positivity)
      _ = _ := by rw [← hew]; field_simp
  have hnoise : 2*e^2/(θ/131072) ≤ 262144*e*w := by
    calc
      _ = (262144*e^2)*θ⁻¹ := by ring
      _ ≤ (262144*e^2)*w⁻¹ := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by rw [← hew]; field_simp
  change V N ≤ (B+262144)*e*w
  linarith only [hRec, hmain, hnoise]

private theorem dyadic_exp_time {A L N : ℕ} {θ : ℝ}
    (hA : 262144 ≤ A) (ht : (A : ℝ) * (L:ℝ) ≤ (N:ℝ)*θ) :
    Real.exp (-(N:ℝ)*(θ/131072)) ≤ (((2:ℝ)^L)⁻¹)^2 := by
  have hAc : (262144:ℝ) ≤ (A:ℝ) := by exact_mod_cast hA
  have hL : 0 ≤ (L:ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_right hAc hL
  have htime : 2*(L:ℝ) ≤ (N:ℝ)*(θ/131072) := by linarith only [h,ht]
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hl' : Real.log 2 ≤ 1 := by linarith only [hl]
  have hmul := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2*(L:ℝ) by positivity)
  have htime' : (2*(L:ℝ))*Real.log 2 ≤ (N:ℝ)*(θ/131072) := by linarith only [hmul,htime]
  calc
    _ ≤ Real.exp (-((2*(L:ℝ))*Real.log 2)) := Real.exp_le_exp.mpr (by linarith only [htime'])
    _ = _ := by
      rw [show -((2*(L:ℝ))*Real.log 2) = -((2:ℕ)*((L:ℝ)*Real.log 2)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2),
        inv_pow]

/-- Manuscript numerical terminal KL input, conditional on the two upstream
comparison-chain claims (energy recurrence and domination of entropy). -/
theorem selected_kinetic_energy_small
    {A cutoff d j : ℕ} {κ ε B : ℝ} {V : ℕ → ℝ}
    (hAB : 16*(cutoff+10) ≤ A) (hAlarge : 262144 ≤ A)
    (hAj : 2*(j+1) ≤ A) (hκ : 1 ≤ κ) (hκu : κ ≤ size d ε ^ cutoff)
    (hε : 0 < ε) (hε₁ : ε ≤ 1/4) (hB : 0 ≤ B) (hBC : B+262144 ≤ (16:ℝ)^j)
    (hV₀ : 0 ≤ V 0) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let L := bits A K s
    let e := ε₀ A K
    let θ := ξ A K κ
    let N := steps A K s κ
    V 0 ≤ B*(d:ℝ)*(L:ℝ) →
    (∀ n, V (n+1) ≤ (1-θ/131072)*V n + 2*e^2) →
    V N ≤ 2*e := by
  intro s K L e θ N hInit hRec
  obtain ⟨hAK,hfit,hfour,_,_,heDy,hgrowth⟩ :=
    selected_small_growth (d:=d) hAB (show 0 ≤ κ by linarith) hκu
  have hK : 1 ≤ K := by exact Nat.one_le_pow s 2 (by decide)
  have hK16 : 16 ≤ K := by
    change A^2 ≤ K at hAK
    nlinarith only [hAK,hAlarge]
  have hA1 : 1 ≤ A := by omega
  have hL1 : 1 ≤ L := by
    have hs := exponent_ge_four hK16 (s:=s) rfl
    change 1 ≤ K^2*(s*A)
    have hp : 0 < K^2*(s*A) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (by omega))
    omega
  have he : 0 < e := ε₀_pos hK
  have he₁ : e ≤ 1 := by
    change e = ((2:ℝ)^L)⁻¹ at heDy
    rw [heDy, inv_le_one₀ (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have ha : 0 < a A K := a_pos hK
  have hm : 0 < m A K κ := m_pos hK (by linarith)
  have hm₁ : m A K κ ≤ 1 := by
    unfold m
    apply (div_le_one (by linarith only [hκ,ha])).2
    linarith only [hκ]
  have hθ : 0 < θ := by
    change 0 < (1/32:ℝ) * √(m A K κ)
    positivity
  have hθ₁ : θ ≤ 1 := by
    have hs := Real.sqrt_le_sqrt hm₁
    change (1/32:ℝ)*√(m A K κ) ≤ 1
    rw [Real.sqrt_one] at hs
    linarith only [hs]
  have ht : (A : ℝ) * (L:ℝ) ≤ (N:ℝ)*θ := by
    apply (div_le_iff₀ hθ).1
    exact Nat.le_ceil _
  have hAL : (1:ℝ) ≤ (A : ℝ)*(L:ℝ) := by
    have hA1' : (1:ℝ) ≤ A := by exact_mod_cast hA1
    have hL1' : (1:ℝ) ≤ L := by exact_mod_cast hL1
    exact one_le_mul_of_one_le_of_one_le hA1' hL1'
  have hInv : θ⁻¹ ≤ (N:ℝ) := (inv_le_iff_one_le_mul₀ hθ).2 (hAL.trans ht)
  have hExp : Real.exp (-(N:ℝ)*(θ/131072)) ≤ e^2 := by
    rw [show e = ((2:ℝ)^L)⁻¹ from heDy]
    exact dyadic_exp_time hAlarge ht
  have hM' : (d:ℝ)*(L:ℝ) ≤ (d:ℝ)*(L:ℝ)/m A K κ := by
    apply (le_div_iff₀ hm).2
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hm₁ (by positivity : 0 ≤ (d:ℝ)*(L:ℝ))
  have hInit' : V 0 ≤ B*((d:ℝ)*(L:ℝ)/m A K κ) := by
    rw [mul_assoc] at hInit
    exact hInit.trans (mul_le_mul_of_nonneg_left hM' hB)
  have hE := terminal_of_growth he he₁ hθ hθ₁ (by positivity) hB
    hV₀ hInit' hRec hExp hInv hgrowth
  have hShrink : (B+262144)*√e ≤ ε :=
    chosen_epsilon_compensates hε hK hfour hfit hAj (by positivity) hBC
  calc
    _ ≤ (B+262144)*e*√e := hE
    _ = ((B+262144)*√e)*e := by ring
    _ ≤ ε*e := mul_le_mul_of_nonneg_right hShrink he.le
    _ ≤ 2*e := mul_le_mul_of_nonneg_right (by linarith only [hε₁]) he.le

end
end ColdStartV13.ModerateTerminalEnergy
