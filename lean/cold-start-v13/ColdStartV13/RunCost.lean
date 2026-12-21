import ColdStartV13.Precision
import ColdStartV13.VisitCost

/-!
# Deterministic cost of the schedule applied to visit traces

This joins §1 and the §5 counting lemma, including one extra traversal for
the decoder. The bounds apply separately to **each** trace, not just in
expectation. The local scalar estimate is left explicit; the query inequality
does not require it. Relating a trace to an executable sampler, counting
arithmetic for its tables, and the large-condition-number branch remain
separate issues.
-/

namespace ColdStartV13.Precision

open Real VisitCost

noncomputable section

variable {A K s d C : ℕ} {κ u : ℝ}

/-- The nonconstant case in the final logarithmic estimate. -/
private theorem test_half {j : ℕ} (hj : 2 ≤ j) (hu : W j < u) :
    (2 * (j:ℝ)) * log (2 * (j:ℝ)) ≤ 4 * √(log u * log (log u)) := by
  have hj2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : 0 < (j:ℝ) := by linarith
  have hjl := log_le_log (by norm_num : (0:ℝ) < 2) hj2
  have hl : (1:ℝ)/2 ≤ log j := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hw : (j:ℝ)^2 * log j ≤ log u := by
    have he := log_le_log (show 0 < W j by unfold W; positivity) hu.le
    rw [W, log_pow, Nat.cast_pow] at he
    exact he
  have hju : (j:ℝ) ≤ log u := by
    apply le_trans _ hw
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (j:ℝ))]
  have hs : (j:ℝ) * log j ≤ √(log u * log (log u)) := by
    apply le_sqrt_of_sq_le
    calc
      _ = ((j:ℝ)^2 * log j) * log j := by ring
      _ ≤ _ := mul_le_mul hw (log_le_log hj0 hju) (by linarith) (by linarith)
  rw [log_mul (by norm_num) hj0.ne']
  nlinarith [mul_le_mul_of_nonneg_left hjl hj0.le]

/-- The *least* dyadic choice is essential here. When K/2 fails the
constant cutoff, its cost is independent of d, κ and ε. -/
theorem selected_log_bound (hs : s = depthExponent A u) (h : K = 2^s)
    (hk : 16 ≤ K) :
    (K : ℝ) * log K ≤ (2*(A:ℝ)^2)^2 + 4 * √(log u * log (log u)) := by
  let j := 2 ^ (s-1)
  have hs4 := exponent_ge_four hk h
  have hj : K = 2 * j := by
    dsimp [j]
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s), h]
  have hj2 : 2 ≤ j := by omega
  by_cases hcut : A^2 ≤ j
  · have hu : W j < u := by
      by_contra! hi
      exact selected_minimal A u (show s-1 < depthExponent A u by omega) ⟨hcut, hi⟩
    rw [hj, Nat.cast_mul, Nat.cast_ofNat]
    exact (test_half hj2 hu).trans (le_add_of_nonneg_left (sq_nonneg _))
  · have hk0 : (0:ℝ) < K := by positivity
    have hka : (K:ℝ) ≤ 2 * (A:ℝ)^2 := by exact_mod_cast (show K ≤ 2*A^2 by omega)
    have hl : log K ≤ (K:ℝ) := by linarith [log_le_sub_one_of_pos hk0]
    calc
      _ ≤ (K:ℝ)^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hl hk0.le
      _ ≤ (2*(A:ℝ)^2)^2 := pow_le_pow_left₀ hk0.le hka 2
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- Q = n^K = 1/q. Keeping Q as a cast of an integer helps connect
the logarithmic estimate to the actual natural-number visit count. -/
def Q (A K : ℕ) : ℝ := (↑(n A K ^ K) : ℝ)

theorem Q_ge_one (hk : 1 ≤ K) : 1 ≤ Q A K := by
  have h : 1 ≤ n A K ^ K := Nat.pow_pos (Nat.pow_pos (Nat.pow_pos hk))
  unfold Q
  exact_mod_cast h

theorem inv_a_eq : (a A K)⁻¹ = Q A K ^ A := by
  rw [a, q, Q, inv_pow, inv_inv, Nat.cast_pow]

/-- Avoid a spurious linear dependence on κ by taking the square root
before absorbing the precision factors. -/
theorem sqrt_inv_m_le (hk : 1 ≤ K) (hκ : 1 ≤ κ) :
    √(m A K κ)⁻¹ ≤ 2 * √κ * Q A K ^ A := by
  have ha := a_pos (A := A) hk
  have hu : 1 ≤ Q A K ^ A := one_le_pow₀ (Q_ge_one hk)
  have hκ0 : 0 ≤ κ := by linarith
  have hq : 0 ≤ Q A K ^ A := by linarith
  apply sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by positivity) hq, ?_⟩
  rw [m, inv_div, add_div, div_self ha.ne', div_eq_mul_inv, inv_a_eq, mul_pow, mul_pow,
    sq_sqrt hκ0]
  have h1 := one_le_mul_of_one_le_of_one_le hκ hu
  have h2 := mul_le_mul_of_nonneg_left
    (show Q A K ^ A ≤ (Q A K ^ A)^2 by nlinarith) hκ0
  linarith

theorem AL_le_Q (h : K = 2^s) (hk : 16 ≤ K) (ha : 1 ≤ A) (hA : A^2 ≤ K) :
    (A : ℝ) * bits A K s ≤ Q A K := by
  have hk1 : 1 ≤ K := by omega
  have haK : A ≤ K := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hA
  have ht : A * bits A K s ≤ n A K ^ K := by
    calc
      _ ≤ K * K^3 := Nat.mul_le_mul haK (bits_le hk h hA)
      _ = K^4 := by ring
      _ ≤ n A K := Nat.pow_le_pow_left (Nat.le_self_pow (by omega : A ≠ 0) _) _
      _ ≤ _ := Nat.le_self_pow (by omega) _
  unfold Q
  exact_mod_cast ht

/-- One full traversal *in addition* to the N physical steps is enough
for a decoder prefix. This bound charges it in full. -/
theorem steps_with_decoder (h : K = 2^s) (hk : 16 ≤ K) (ha : 1 ≤ A)
    (hA : A^2 ≤ K) (hκ : 1 ≤ κ) :
    ((steps A K s κ + 1 : ℕ) : ℝ) ≤ 66 * √κ * Q A K ^ (A+1) := by
  have hk1 : 1 ≤ K := by omega
  have hq := Q_ge_one (A:=A) hk1
  have hq0 : 0 < Q A K := by linarith
  have hu := one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr hκ)
    (one_le_pow₀ (n:=A+1) hq)
  have hm := m_pos (A:=A) hk1 (by linarith : 0 ≤ κ)
  have hx : 0 < ξ A K κ := by unfold ξ; positivity
  have hp : (A:ℝ) * bits A K s / ξ A K κ ≤ 64 * √κ * Q A K ^ (A+1) := by
    calc
      _ = (A:ℝ) * bits A K s * 32 * √(m A K κ)⁻¹ := by
        rw [ξ, sqrt_inv, div_eq_mul_inv, mul_inv, one_div, inv_inv]
        ring
      _ ≤ Q A K * 32 * (2 * √κ * Q A K ^ A) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (AL_le_Q h hk ha hA) (by norm_num))
          (sqrt_inv_m_le hk1 hκ) (by positivity) (by positivity)
      _ = _ := by ring
  rw [Nat.cast_add, Nat.cast_one, steps]
  have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ (A:ℝ) * bits A K s / ξ A K κ)
  linarith

def coefficient (A : ℕ) : ℝ := 4 * A * ((A:ℝ)+2)

/-- Both constants are functions of the fixed absolute A only. -/
def allowance (A : ℕ) (u κ : ℝ) : ℝ :=
  (66 * exp (coefficient A * (2*(A:ℝ)^2)^2)) * √κ *
    exp ((4 * coefficient A) * √(log u * log (log u)))

theorem Q_exp (hk : 1 ≤ K) :
    Q A K ^ (A+2) = exp (coefficient A * ((K:ℝ) * log K)) := by
  have hq : 0 < Q A K := lt_of_lt_of_le zero_lt_one (Q_ge_one hk)
  rw [← exp_log (pow_pos hq (A+2)), log_pow, Q, n, M₀, coefficient]
  push_cast
  simp only [log_pow]
  norm_num
  ring

theorem allowance_bound (hs : s = depthExponent A u) (h : K = 2^s)
    (hk : 16 ≤ K) (ha : 1 ≤ A) (hκ : 1 ≤ κ) :
    ((steps A K s κ + 1 : ℕ) : ℝ) * Q A K ≤ allowance A u κ := by
  have hA : A^2 ≤ K := by
    rw [h, hs]
    exact (selected_fit A u).1
  have hk1 : 1 ≤ K := by omega
  have hq : 0 < Q A K := lt_of_lt_of_le zero_lt_one (Q_ge_one hk1)
  have hc : 0 ≤ coefficient A := by unfold coefficient; positivity
  calc
    _ ≤ 66 * √κ * Q A K ^ (A+1) * Q A K :=
      mul_le_mul_of_nonneg_right (steps_with_decoder h hk ha hA hκ) hq.le
    _ = 66 * √κ * exp (coefficient A * ((K:ℝ) * log K)) := by
      rw [← Q_exp hk1, mul_assoc (66 * √κ), ← pow_succ]
    _ ≤ 66 * √κ * exp (coefficient A * ((2*(A:ℝ)^2)^2 + 4 * √(log u * log (log u)))) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (selected_log_bound hs h hk) hc)) (by positivity)
    _ = allowance A u κ := by
      rw [mul_add (coefficient A), exp_add, ← mul_assoc (coefficient A) 4,
        mul_comm (coefficient A) 4, allowance]
      ring

private theorem sum_bound {N : ℕ} {v : ℕ} (f : Fin N → ℕ) (hf : ∀ i, f i ≤ v) :
    ((∑ i, f i : ℕ) : ℝ) ≤ (N:ℝ) * v := by
  have h := Finset.sum_le_card_nsmul Finset.univ f v (fun i _ => hf i)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
  exact_mod_cast h

/-- Every trace of the prescribed length, including adaptive choices of
reference slots and early decoder termination, obeys the uniform gradient
budget; the scalar conclusion requires only the stated local charges.
No expectation, asymptotic parameter, or unstated probability qualifier. -/
theorem run_bound (hs : s = depthExponent A u) (h : K = 2^s)
    (hk : 16 ≤ K) (ha : 1 ≤ A) (hκ : 1 ≤ κ)
    (t : Fin (steps A K s κ + 1) → Traversal (M₀ A K) (K/2)) :
    ((∑ i, (t i).cost queries : ℕ) : ℝ) ≤ allowance A u κ ∧
    (∀ d C : ℕ, C+2 ≤ K/4 → (∀ i, (t i).within scalars (d * n A K ^ C)) →
      ((∑ i, (t i).cost scalars : ℕ) : ℝ) ≤ (d:ℝ) * allowance A u κ) := by
  have hk1 : 1 ≤ K := by omega
  have hn : 0 < n A K := Nat.pow_pos (Nat.pow_pos hk1)
  have h4 := Nat.mod_eq_zero_of_dvd (four_dvd hk h)
  have he := allowance_bound hs h hk ha hκ
  constructor
  · apply le_trans _ he
    apply sum_bound (v := n A K ^ K)
    intro i
    exact (((t i).queries_le (by omega)).trans (fan_pow_le (by omega) h4 ha)).trans
      (Nat.pow_le_pow_right hn (by omega))
  · intro d C hc ht
    have hcost (i : Fin (steps A K s κ + 1)) : (t i).cost scalars ≤ d * n A K ^ K :=
      (traversal_bound (by omega) h4 ha hc (t i) (ht i)).2.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega)))
    calc
      _ ≤ ((steps A K s κ + 1 : ℕ) : ℝ) * ((d * n A K ^ K : ℕ) : ℝ) :=
        sum_bound _ hcost
      _ = (d:ℝ) * (((steps A K s κ + 1 : ℕ) : ℝ) * Q A K) := by
        rw [Nat.cast_mul, Q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

end

end ColdStartV13.Precision
