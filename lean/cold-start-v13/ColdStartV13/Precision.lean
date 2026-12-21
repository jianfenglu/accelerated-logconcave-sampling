import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integer schedule and (small-growth) of cold-start-local-v13, §1

Here A,B stand for A₀,B₀. The dyadic exponent s is selected by the
manuscript's two tests. We use s·A, not a real logarithm, to compute the
number of doublings to M₀. The growth proof works for 16(B+10) ≤ A.
This is the numerical schedule; it is not an implementation of the sampler.
-/

namespace ColdStartV13.Precision

noncomputable section

def size (d : ℕ) (ε : ℝ) : ℝ := max (max (d : ℝ) ε⁻¹) 16

def W (K : ℕ) : ℝ := (K : ℝ) ^ (K^2)

def fits (A : ℕ) (u : ℝ) (s : ℕ) : Prop :=
  A^2 ≤ 2^s ∧ u ≤ W (2^s)

theorem W_dominates {K : ℕ} (hK : 1 ≤ K) : (K : ℝ) ≤ W K := by
  have h : K ≤ K ^ (K ^ 2) := Nat.le_self_pow (by positivity) _
  unfold W
  exact_mod_cast h

theorem exists_fit (A : ℕ) (u : ℝ) : ∃ s, fits A u s := by
  obtain ⟨i, hi⟩ := exists_nat_ge u
  let s := max (A^2) i
  have hs : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  refine ⟨s, (le_max_left _ _).trans hs, hi.trans ?_⟩
  have h : i ≤ 2^s := (le_max_right _ _).trans hs
  exact (Nat.cast_le.mpr h).trans (W_dominates (Nat.pow_pos (by decide : 0 < 2)))

open Classical in
def depthExponent (A : ℕ) (u : ℝ) : ℕ := Nat.find (exists_fit A u)

theorem selected_fit (A : ℕ) (u : ℝ) : fits A u (depthExponent A u) := by
  classical
  exact Nat.find_spec (exists_fit A u)

theorem selected_minimal (A : ℕ) (u : ℝ) {s : ℕ} (h : s < depthExponent A u) :
    ¬fits A u s := by
  classical
  exact Nat.find_min (exists_fit A u) h

def M₀ (A K : ℕ) := K^A

def n (A K : ℕ) := M₀ A K ^ 4

def q (A K : ℕ) : ℝ := ((n A K : ℝ) ^ K)⁻¹

def a (A K : ℕ) : ℝ := q A K ^ A

def ε₀ (A K : ℕ) : ℝ := q A K ^ (K/4)

def bits (A K s : ℕ) := K^2 * (s*A)

def m (A K : ℕ) (κ : ℝ) := a A K / (κ + a A K)

def ξ (A K : ℕ) (κ : ℝ) := (1/32 : ℝ) * Real.sqrt (m A K κ)

def steps (A K s : ℕ) (κ : ℝ) := ⌈(A : ℝ) * bits A K s / ξ A K κ⌉₊

variable {A B K s d : ℕ} {ε κ u : ℝ}

theorem M₀_dyadic (h : K = 2^s) : M₀ A K = 2^(s*A) := by
  rw [M₀, h, pow_mul]

theorem exponent_ge_four (hk : 16 ≤ K) (h : K = 2^s) : 4 ≤ s := by
  by_contra! hl
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 3 by omega)
  omega

theorem four_dvd (hk : 16 ≤ K) (h : K = 2^s) : 4 ∣ K := by
  have hl := exponent_ge_four hk h
  rw [h]
  exact pow_dvd_pow 2 (show 2 ≤ s by omega)

private theorem square_le_pow_two (hs : 4 ≤ s) : s^2 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2]
    nlinarith

theorem bits_le (hk : 16 ≤ K) (h : K = 2^s) (hA : A^2 ≤ K) :
    bits A K s ≤ K^3 := by
  have hs := (square_le_pow_two (exponent_ge_four hk h)).trans_eq h.symm
  have hsa : s*A ≤ K := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, pow_two K]
    exact Nat.mul_le_mul hs hA
  exact (Nat.mul_le_mul_left (K^2) hsa).trans_eq (pow_succ K 2).symm

theorem q_pos (hK : 1 ≤ K) : 0 < q A K := by
  unfold q n M₀
  positivity

theorem a_pos (hK : 1 ≤ K) : 0 < a A K := pow_pos (q_pos hK) _

theorem ε₀_pos (hK : 1 ≤ K) : 0 < ε₀ A K := pow_pos (q_pos hK) _

theorem inv_ε₀ (h4 : 4 ∣ K) : (ε₀ A K)⁻¹ = W K ^ A := by
  unfold ε₀ q n M₀ W
  rw [inv_pow, inv_inv]
  push_cast
  simp only [← pow_mul]
  congr 1
  calc
    A * 4 * K * (K/4) = K * (4 * (K/4)) * A := by ring
    _ = K^2 * A := by rw [Nat.mul_div_cancel' h4, pow_two]

theorem ε₀_dyadic (hk : 16 ≤ K) (h : K = 2^s) :
    ε₀ A K = ((2 : ℝ)^bits A K s)⁻¹ := by
  apply inv_injective
  rw [inv_inv, inv_ε₀ (four_dvd hk h), W, bits]
  have he : (K : ℝ) = (2 : ℝ)^s := by exact_mod_cast h
  rw [he, ← pow_mul, ← pow_mul, show s * (K^2 * A) = K^2 * (s*A) by ring]

theorem inv_a_le (hK : 1 ≤ K) (hA : A^2 ≤ K) : (a A K)⁻¹ ≤ W K ^ 4 := by
  unfold a q n M₀ W
  rw [inv_pow, inv_inv]
  push_cast
  simp only [← pow_mul]
  apply pow_le_pow_right₀ (by exact_mod_cast hK : 1 ≤ (K : ℝ))
  calc
    A * 4 * K * A = A^2 * K * 4 := by ring
    _ ≤ K * K * 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K hA)
    _ = K^2 * 4 := by ring

theorem W_ge (hk : 32 ≤ K) : 32 ≤ W K :=
  (show (32 : ℝ) ≤ K by exact_mod_cast hk).trans (W_dominates (by omega))

private theorem plus_one {x y : ℝ} {j : ℕ} (hy : 2 ≤ y) (h : x ≤ y^j) :
    x + 1 ≤ y^(j+1) := by
  have hu : 1 ≤ y^j := one_le_pow₀ (by linarith)
  rw [pow_succ]
  nlinarith

theorem m_pos (hk : 1 ≤ K) (hκ : 0 ≤ κ) : 0 < m A K κ :=
  div_pos (a_pos hk) (add_pos_of_nonneg_of_pos hκ (a_pos hk))

theorem inv_m_le (hk : 32 ≤ K) (hA : A^2 ≤ K) (hκ : 0 ≤ κ)
    (hκu : κ ≤ W K ^ B) : (m A K κ)⁻¹ ≤ W K ^ (B+5) := by
  have hk1 : 1 ≤ K := by omega
  have ha := a_pos (A := A) hk1
  rw [m, inv_div, add_div, div_self ha.ne', div_eq_mul_inv]
  apply plus_one (by linarith [W_ge hk])
  rw [pow_add]
  exact mul_le_mul hκu (inv_a_le hk1 hA) (by positivity)
    (le_trans hκ hκu)

private theorem sqrt_le_of_le {x y : ℝ} (hy : 1 ≤ y) (h : x ≤ y) : √x ≤ y :=
  Real.sqrt_le_iff.mpr ⟨by linarith, h.trans (by nlinarith)⟩

theorem steps_le (hk : 32 ≤ K) (hA : A^2 ≤ K) (hb : bits A K s ≤ K^3)
    (hκ : 0 ≤ κ) (hκu : κ ≤ W K ^ B) :
    (steps A K s κ : ℝ) ≤ W K ^ (B+9) := by
  have hk1 : 1 ≤ K := by omega
  have hw := W_ge hk
  have hw1 : 1 ≤ W K := by linarith
  have hks : K^3 ≤ K^(K^2) := Nat.pow_le_pow_right hk1 (by nlinarith)
  have hal : (A : ℝ) ≤ W K := by
    have ha : A ≤ K := (Nat.le_self_pow (by decide : 2 ≠ 0) A).trans hA
    exact (Nat.cast_le.mpr ha).trans (W_dominates hk1)
  have hbl : (bits A K s : ℝ) ≤ W K := by
    unfold W
    exact_mod_cast hb.trans hks
  have hm := m_pos (A := A) hk1 hκ
  have hx : 0 < ξ A K κ := by unfold ξ; positivity
  have hs : √(m A K κ)⁻¹ ≤ W K ^ (B+5) :=
    sqrt_le_of_le (one_le_pow₀ hw1) (inv_m_le hk hA hκ hκu)
  unfold steps
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (A:ℝ)*bits A K s/ξ A K κ)).le.trans ?_
  apply plus_one (by linarith)
  calc
    _ = (A:ℝ) * bits A K s * 32 * √(m A K κ)⁻¹ := by
      rw [ξ, Real.sqrt_inv, div_eq_mul_inv, mul_inv, one_div, inv_inv]
      ring
    _ ≤ W K * W K * W K * W K ^ (B+5) :=
      mul_le_mul (mul_le_mul (mul_le_mul hal hbl (by positivity) (by linarith))
        hw (by norm_num) (by positivity)) hs (by positivity) (by positivity)
    _ = _ := by ring

/-- §1 (small-growth) on the moderate condition-number branch. -/
theorem small_growth (hk : 32 ≤ K) (h : K = 2^s)
    (hA : A^2 ≤ K) (hAB : 16*(B+10) ≤ A)
    (hd : (d : ℝ) ≤ W K) (hκ : 0 ≤ κ) (hκu : κ ≤ W K ^ B) :
    (steps A K s κ : ℝ) + √((d : ℝ) * bits A K s / m A K κ)
      ≤ ε₀ A K ^ (-(1/16 : ℝ)) := by
  have hk1 : 1 ≤ K := by omega
  have hw := W_ge hk
  have hw1 : 1 ≤ W K := by linarith
  have hb := bits_le (by omega) h hA
  have hbl : (bits A K s : ℝ) ≤ W K := by
    have hks : K^3 ≤ K^(K^2) := Nat.pow_le_pow_right hk1 (by nlinarith)
    unfold W
    exact_mod_cast hb.trans hks
  have hm := m_pos (A := A) hk1 hκ
  have hsum : (steps A K s κ : ℝ) + √((d : ℝ) * bits A K s / m A K κ) ≤
      W K ^ (B+10) := by
    have hr : √((d : ℝ) * bits A K s / m A K κ) ≤ W K ^ (B+9) := by
      apply sqrt_le_of_le (one_le_pow₀ hw1)
      rw [div_eq_mul_inv]
      calc
        _ ≤ W K * W K * W K ^ (B+5) :=
          mul_le_mul (mul_le_mul hd hbl (by positivity) (by linarith))
            (inv_m_le hk hA hκ hκu) (by positivity) (by positivity)
        _ = W K ^ (B+7) := by ring
        _ ≤ _ := pow_le_pow_right₀ hw1 (by omega)
    calc
      _ ≤ W K ^ (B+9) + W K ^ (B+9) := add_le_add (steps_le hk hA hb hκ hκu) hr
      _ ≤ W K ^ (B+9) * W K := by
        rw [← mul_two]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = W K ^ (B+10) := (pow_succ _ (B+9)).symm
  have he := ε₀_pos (A := A) hk1
  refine hsum.trans ?_
  rw [one_div, Real.rpow_neg he.le, ← Real.inv_rpow he.le]
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)).mpr
  rw [show (16:ℝ) = ((16:ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul,
    inv_ε₀ (four_dvd (by omega) h)]
  exact pow_le_pow_right₀ hw1 (by omega)

/-- K, L and N for the actual max and least dyadic choice, not arbitrary
larger guesses. The large-κ fallback is deliberately not assumed here. -/
theorem selected_small_growth (hAB : 16*(B+10) ≤ A)
    (hκ : 0 ≤ κ) (hκu : κ ≤ size d ε ^ B) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    A^2 ≤ K ∧ size d ε ≤ W K ∧ 4 ∣ K ∧ M₀ A K = 2^(s*A) ∧
    bits A K s ≤ K^3 ∧ ε₀ A K = ((2 : ℝ)^bits A K s)⁻¹ ∧
    (steps A K s κ : ℝ) + √((d : ℝ) * bits A K s / m A K κ)
      ≤ ε₀ A K ^ (-(1/16 : ℝ)) := by
  intro s K
  have hs : A^2 ≤ K ∧ size d ε ≤ W K := selected_fit A (size d ε)
  have hk : 32 ≤ K := le_trans (by nlinarith) hs.1
  have h16 : 16 ≤ K := by omega
  have hd : (d:ℝ) ≤ size d ε := (le_max_left _ _).trans (le_max_left _ _)
  have hu : 0 ≤ size d ε := le_trans (by positivity) hd
  exact ⟨hs.1, hs.2, four_dvd h16 (s:=s) rfl, M₀_dyadic rfl, bits_le h16 rfl hs.1,
    ε₀_dyadic h16 rfl, small_growth hk rfl hs.1 hAB (hd.trans hs.2) hκ
      (hκu.trans (pow_le_pow_left₀ hu hs.2 B))⟩

/-- §4 uses L³ ≤ √M₀ to control the differentiated primitive. -/
theorem bits_cube_le (hk : 16 ≤ K) (h : K = 2^s) (hA : A^2 ≤ K) (ha : 18 ≤ A) :
    (bits A K s : ℝ)^3 ≤ √(M₀ A K : ℝ) := by
  have ht : (bits A K s ^ 3)^2 ≤ M₀ A K := by
    calc
      _ ≤ ((K^3)^3)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (bits_le hk h hA) _) _
      _ = K^18 := by ring
      _ ≤ K^A := Nat.pow_le_pow_right (by omega) ha
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast ht)

end

end ColdStartV13.Precision
