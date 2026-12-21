import ColdStartV13.Precision

/-!
# Radius and speed invariants of §5

The eighth root is the composition of three square roots, not an additional
real-power oracle. The trajectory statements apply to arbitrary choices of
output and reference, including jumps to a previously constructed row.
-/

namespace ColdStartV13.VisitScales

open Real

noncomputable section

def eighth (x : ℝ) := √(√(√x))
def R (q τ : ℝ) := q^2 * max 1 (eighth τ)
def U (q τ : ℝ) := τ * R q τ
def V (q τ : ℝ) := τ / (2 * R q τ)^3
def cap (q : ℝ) := ((2 * q^2)⁻¹)^8

variable {q τ x y : ℝ}

theorem eighth_pow (hx : 0 ≤ x) : eighth x ^ 8 = x := by
  rw [eighth, show 8 = (2*2)*2 by decide, pow_mul, pow_mul,
    sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt hx]

theorem eighth_mono : Monotone eighth :=
  fun _ _ h => sqrt_le_sqrt (sqrt_le_sqrt (sqrt_le_sqrt h))

theorem R_lower (q τ : ℝ) : q^2 ≤ R q τ :=
  le_mul_of_one_le_right (sq_nonneg q) (le_max_left _ _)

theorem R_pos (hq : 0 < q) (τ : ℝ) : 0 < R q τ :=
  lt_of_lt_of_le (by positivity) (R_lower q τ)

theorem R_small (q : ℝ) (ht : τ ≤ 1) : R q τ = q^2 := by
  have h : eighth τ ≤ 1 := sqrt_le_one.mpr (sqrt_le_one.mpr (sqrt_le_one.mpr ht))
  rw [R, max_eq_left h, mul_one]

theorem R_mono (q : ℝ) : Monotone (R q) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (max_le_max le_rfl (eighth_mono h)) (sq_nonneg _)

theorem U_mono (q : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : U q x ≤ U q y :=
  mul_le_mul hxy (R_mono q hxy) ((sq_nonneg q).trans (R_lower q x)) (hx.trans hxy)

/-- Below 1 the rescaled V is the identity; above 1 it is the fifth
power of the eighth root. This makes monotonicity explicit. -/
theorem V_rescaled (hq : 0 < q) (ht : 0 ≤ τ) :
    (2*q^2)^3 * V q τ = min τ (eighth τ ^ 5) := by
  have he : 0 ≤ eighth τ := sqrt_nonneg _
  rcases le_total τ 1 with hl | hl
  · have he1 : eighth τ ≤ 1 := sqrt_le_one.mpr (sqrt_le_one.mpr (sqrt_le_one.mpr hl))
    have h5 : τ ≤ eighth τ ^ 5 := by
      conv => lhs; rw [← eighth_pow ht]
      exact pow_le_pow_of_le_one he he1 (by decide)
    rw [min_eq_left h5, V, R_small q hl]
    field_simp
  · have he1 : 1 ≤ eighth τ := one_le_sqrt.mpr (one_le_sqrt.mpr (one_le_sqrt.mpr hl))
    have h5 : eighth τ ^ 5 ≤ τ := by
      conv => rhs; rw [← eighth_pow ht]
      exact pow_le_pow_right₀ he1 (by decide)
    have hep : 0 < eighth τ := by linarith
    rw [min_eq_right h5, V, R, max_eq_right he1]
    field_simp
    exact (eighth_pow ht).symm

theorem V_mono (hq : 0 < q) (hx : 0 ≤ x) (hxy : x ≤ y) : V q x ≤ V q y := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*q^2)^3)
  rw [V_rescaled hq hx, V_rescaled hq (hx.trans hxy)]
  exact min_le_min hxy (pow_le_pow_left₀ (sqrt_nonneg _) (eighth_mono hxy) _)

theorem cap_ge_one (hq : 0 < q) (hq2 : q ≤ 1/2) : 1 ≤ cap q := by
  have h : 2 * q^2 ≤ 1 := by nlinarith
  exact one_le_pow₀ ((one_le_inv₀ (by positivity)).mpr h)

theorem cap_le (hq : 0 < q) : cap q ≤ (q^16)⁻¹ := by
  rw [cap, inv_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  calc
    _ = (q^2)^8 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _

theorem R_cap (hq : 0 < q) (hq2 : q ≤ 1/2) : R q (cap q) = 1/2 := by
  have h : 2 * q^2 ≤ 1 := by nlinarith
  have he : eighth (cap q) = (2 * q^2)⁻¹ := by
    apply (pow_left_inj₀ (sqrt_nonneg _) (by positivity) (by decide : 8 ≠ 0)).mp
    exact eighth_pow (show 0 ≤ cap q by unfold cap; positivity)
  rw [R, he, max_eq_right ((one_le_inv₀ (by positivity)).mpr h)]
  field_simp

theorem V_cap (hq : 0 < q) (hq2 : q ≤ 1/2) : V q (cap q) = cap q := by
  rw [V, R_cap hq hq2]
  ring

theorem one_step (hq : 0 < q) (hq2 : q ≤ 1/2) (ht : 0 < τ) (htc : τ ≤ cap q) :
    q^2 ≤ R q τ ∧ R q τ ≤ 1/2 ∧ 0 < U q τ ∧ U q τ ≤ τ ∧ τ ≤ V q τ ∧ V q τ ≤ cap q := by
  have hr := (R_mono q htc).trans_eq (R_cap hq hq2)
  have hp := R_pos hq τ
  refine ⟨R_lower _ _, hr, mul_pos ht hp, mul_le_of_le_one_right ht.le (by linarith),
    ?_, (V_mono hq ht.le htc).trans_eq (V_cap hq hq2)⟩
  apply (le_div_iff₀ (show 0 < (2 * R q τ)^3 by positivity)).mpr
  exact mul_le_of_le_one_right ht.le (pow_le_one₀ (by positivity) (by linarith))

/-- A row present in the current scope after t descents. The `older`
constructor allows an ancestor row to remain accessible: a reference
call need not descend to a newly generated grid row. A grid row's radial
ratio β is supplied by the local geometric estimate. -/
inductive InScope (q : ℝ) : ℕ → ℝ → ℝ → Prop
  | initial {r : ℝ} (hlo : 1/2 ≤ r) (hhi : r ≤ 1) : InScope q 0 r (1/2)
  | older {t : ℕ} {r δ : ℝ} (prior : InScope q t r δ) : InScope q (t+1) r δ
  | output {t : ℕ} {r δ : ℝ} (prior : InScope q t r δ) :
      InScope q (t+1) (r * R q (r*δ)) δ
  | grid {t : ℕ} {r δ β : ℝ} (prior : InScope q t r δ)
      (hβ : R q (r*δ) / 2 ≤ β) (hβ1 : β ≤ 1) :
      InScope q (t+1) (r * β) (V q (r*δ) / (r * β))

variable {t K A : ℕ} {r δ : ℝ}

theorem InScope.bounds (row : InScope q t r δ) (hq : 0 < q) (hq2 : q ≤ 1/2) :
    0 < r ∧ r ≤ 1 ∧ 1/2 ≤ δ ∧ r*δ ≤ cap q ∧ (q^2/2)^t / 2 ≤ r := by
  have hhalf : q^2/2 ≤ 1 := by nlinarith
  have hstep {i : ℕ} {a : ℝ} (hl : (q^2/2)^i / 2 ≤ a) :
      (q^2/2)^(i+1) / 2 ≤ a * (q^2/2) := by
    rw [pow_succ, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  induction row with
  | initial hlo hhi =>
    exact ⟨by linarith, hhi, le_rfl, le_trans (by linarith) (cap_ge_one hq hq2), by simpa only [pow_zero] using hlo⟩
  | older _ ih =>
    obtain ⟨hp, hr, hd, ht, hl⟩ := ih
    exact ⟨hp, hr, hd, ht, (hstep hl).trans (mul_le_of_le_one_right hp.le hhalf)⟩
  | @output i r δ _ ih =>
    obtain ⟨hp, hr, hd, ht, hl⟩ := ih
    obtain ⟨hlr, hur, _, hu, _, _⟩ := one_step hq hq2 (by nlinarith : 0 < r*δ) ht
    have hR := R_pos hq (r*δ)
    refine ⟨by positivity, (mul_le_of_le_one_right hp.le (by linarith : R q (r*δ) ≤ 1)).trans hr,
      hd, ?_, (hstep hl).trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)⟩
    rw [mul_right_comm]
    exact hu.trans ht
  | @grid i r δ β _ hβ hβ1 ih =>
    obtain ⟨hp, hr, hd, ht, hl⟩ := ih
    obtain ⟨hlr, _, _, _, hv, hvc⟩ := one_step hq hq2 (by nlinarith : 0 < r*δ) ht
    have hβ0 : 0 < β := by linarith [R_pos hq (r*δ)]
    have hb := mul_le_of_le_one_right hp.le hβ1
    refine ⟨by positivity, hb.trans hr, ?_, ?_,
      (hstep hl).trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)⟩
    · apply (le_div_iff₀ (by positivity)).mpr
      exact le_trans (by nlinarith) hv
    · rwa [mul_div_cancel₀ _ (by positivity : r*β ≠ 0)]

/-- On the physical tree the speed stays c = 1/2. -/
theorem InScope.physical (row : InScope q t r (1/2)) (hq : 0 < q) (hq2 : q ≤ 1/2) :
    R q (r*(1/2)) = q^2 := by
  have hr := (row.bounds hq hq2).2.1
  exact R_small q (by linarith)

theorem schedule_q (hk : 1 ≤ K) (hn : 2 ≤ Precision.n A K) :
    0 < Precision.q A K ∧ Precision.q A K ≤ 1/2 ∧
    (Precision.q A K)^2 * (2:ℝ)^(K/2) ≤ 1 := by
  have hn2 : (2:ℝ) ≤ Precision.n A K := by exact_mod_cast hn
  have hk2 : (2:ℝ) ≤ (Precision.n A K : ℝ)^K :=
    hn2.trans (by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ Precision.n A K by linarith) hk)
  have hkp : 0 < (Precision.n A K : ℝ)^K := by linarith
  refine ⟨Precision.q_pos hk, ?_, ?_⟩
  · rw [Precision.q, one_div]
    exact (inv_le_inv₀ hkp (by norm_num)).mpr hk2
  · rw [Precision.q, inv_pow, ← div_eq_inv_mul, div_le_one (by positivity)]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show K/2 ≤ K by omega)).trans
      ((pow_le_pow_left₀ (by norm_num) hn2 K).trans (by nlinarith))

theorem depth_radius (hq : 0 < q) (hq2 : q ≤ 1/2) (hqk : q^2 * (2:ℝ)^(K/2) ≤ 1)
    (he : 2 ∣ K) (ht : t < K/2) : q^K ≤ (q^2/2)^t / 2 := by
  have hr : q^2/2 ≤ 1 := by nlinarith
  have hke : K = 2*((K/2-1)+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ K/2), Nat.mul_div_cancel' he]
  have hqt : q^K = (q^2)^(K/2-1) * q^2 := by
    conv => lhs; rw [hke, pow_mul, pow_succ]
  calc
    _ ≤ (q^2/2)^(K/2-1) / 2 := by
      rw [hqt, div_pow, div_div, ← pow_succ (2:ℝ),
        Nat.sub_add_cancel (by omega : 1 ≤ K/2)]
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hqk
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) hr (by omega)) (by norm_num)

/-- §5 bounds at every reachable depth, including references to any
previously allocated table. The +1 in depth is the initial root. -/
theorem scheduled_row (hk : 16 ≤ K) (ha : 1 ≤ A) (he : 2 ∣ K) (ht : t < K/2)
    (row : InScope (Precision.q A K) t r δ) :
    (Precision.q A K)^K ≤ r ∧ r ≤ 1 ∧ 1/2 ≤ δ ∧
    r*δ ≤ ((Precision.q A K)^16)⁻¹ ∧
    (Precision.q A K)^2 ≤ R (Precision.q A K) (r*δ) ∧ R (Precision.q A K) (r*δ) ≤ 1/2 := by
  have hn : 2 ≤ Precision.n A K :=
    (show 2 ≤ K by omega).trans ((Nat.le_self_pow (by omega : A ≠ 0) _).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  obtain ⟨hp, hq, hqk⟩ := schedule_q (by omega) hn
  obtain ⟨hr0, hr, hd, hc, hl⟩ := row.bounds hp hq
  have hR := one_step hp hq (by nlinarith : 0 < r*δ) hc
  exact ⟨(depth_radius hp hq hqk he ht).trans hl, hr, hd, hc.trans (cap_le hp), hR.1, hR.2.1⟩

end

end ColdStartV13.VisitScales
