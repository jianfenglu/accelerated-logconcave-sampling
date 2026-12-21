import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cosine rules in cold-start-local-v13, §4

These are the actual coefficient and node formulas in lines 566–582.
Use the even order `p = 2(n+1)`, so the inner sum has `n` terms.
The manuscript only uses dyadic orders at least four.
-/

namespace ColdStartV13.Quadrature

open Finset

noncomputable section

def order (n : ℕ) : ℕ := 2 * (n + 1)

def angle (p i : ℕ) : ℝ := i * Real.pi / p

def node (p i : ℕ) : ℝ := (1 - Real.cos (angle p i)) / 2

def endpointFactor (p i : ℕ) : ℝ := if i = 0 ∨ i = p then 1 / 2 else 1

def amp (j : ℕ) : ℝ := 2 / (4 * (j + 1 : ℝ) ^ 2 - 1)

def oscillation (n p i : ℕ) : ℝ :=
  ∑ j ∈ range n, amp j * Real.cos (2 * (j + 1 : ℝ) * angle p i)

def weight (n : ℕ) (D : ℝ) (i : ℕ) : ℝ :=
  endpointFactor (order n) i / order n *
    (1 - oscillation n (order n) i - (-1 : ℝ) ^ i / D)

def fejer (n i : ℕ) : ℝ := weight n ((order n : ℝ) - 1) i

def clenshawCurtis (n i : ℕ) : ℝ := weight n ((order n : ℝ) ^ 2 - 1) i

theorem order_pos (n : ℕ) : 0 < order n := by simp [order]

theorem order_ge_two (n : ℕ) : 2 ≤ order n := by unfold order; omega

theorem cast_order (n : ℕ) : (order n : ℝ) = 2 * ((n : ℝ) + 1) := by
  simp [order]

theorem amp_def (j : ℕ) :
    amp j = 1 / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 3) := by
  have h : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h₀ : 4 * (j + 1 : ℝ) ^ 2 - 1 ≠ 0 := by
    apply ne_of_gt
    nlinarith
  unfold amp
  field_simp [h₀]
  ring

theorem amp_pos (j : ℕ) : 0 < amp j := by
  unfold amp
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  apply div_pos (by norm_num)
  nlinarith

theorem sum_amp (n : ℕ) :
    ∑ j ∈ range n, amp j = 1 - 1 / ((order n : ℝ) - 1) := by
  induction n with
  | zero => norm_num [order]
  | succ n ih =>
    rw [sum_range_succ, ih, amp_def, cast_order, cast_order, Nat.cast_succ]
    rw [show 2 * ((n : ℝ) + 1) - 1 = 2 * n + 1 by ring,
      show 2 * (((n : ℝ) + 1) + 1) - 1 = 2 * n + 3 by ring]
    ring

theorem oscillation_bounds (n p i : ℕ) :
    -(∑ j ∈ range n, amp j) ≤ oscillation n p i ∧
      oscillation n p i ≤ ∑ j ∈ range n, amp j := by
  constructor
  · unfold oscillation
    rw [← sum_neg_distrib]
    refine sum_le_sum (fun j _ => ?_)
    rw [← mul_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (amp_pos j).le
  · unfold oscillation
    refine sum_le_sum (fun j _ => ?_)
    conv_rhs => rw [← mul_one (amp j)]
    exact mul_le_mul_of_nonneg_left (Real.cos_le_one _) (amp_pos j).le

theorem angle_reflect {p i : ℕ} (hp : 0 < p) (hi : i ≤ p) :
    angle p (p - i) = Real.pi - angle p i := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [angle, Nat.cast_sub hi]
  field_simp

theorem node_reflect {p i : ℕ} (hp : 0 < p) (hi : i ≤ p) :
    node p (p - i) = 1 - node p i := by
  rw [node, node, angle_reflect hp hi, Real.cos_pi_sub]
  ring

theorem endpointFactor_reflect {p i : ℕ} (hp : 0 < p) (hi : i ≤ p) :
    endpointFactor p (p - i) = endpointFactor p i := by
  have h : p - i = 0 ∨ p - i = p ↔ i = 0 ∨ i = p := by omega
  simp only [endpointFactor, h]

theorem oscillation_reflect (n : ℕ) {p i : ℕ} (hp : 0 < p) (hi : i ≤ p) :
    oscillation n p (p - i) = oscillation n p i := by
  unfold oscillation
  refine sum_congr rfl fun j _ => ?_
  rw [angle_reflect hp hi]
  have he : 2 * (j + 1 : ℝ) * (Real.pi - angle p i) =
      ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) - 2 * (j + 1 : ℝ) * angle p i := by
    push_cast
    ring
  rw [he, Real.cos_nat_mul_two_pi_sub]

theorem negOne_reflect (n : ℕ) {i : ℕ} (hi : i ≤ order n) :
    (-1 : ℝ) ^ (order n - i) = (-1) ^ i := by
  have h₀ : (-1 : ℝ) ^ (order n) = 1 :=
    (show Even (order n) from ⟨n+1, by unfold order; omega⟩).neg_one_pow
  have ha : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hb : (-1 : ℝ) ^ (order n - i) * (-1) ^ i = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hi, h₀]
  calc
    _ = (-1 : ℝ) ^ (order n - i) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) := by
      rw [← pow_two, ha, mul_one]
    _ = _ := by rw [← mul_assoc, hb, one_mul]

theorem weight_reflect (n : ℕ) (D : ℝ) {i : ℕ} (hi : i ≤ order n) :
    weight n D (order n - i) = weight n D i := by
  unfold weight
  rw [endpointFactor_reflect (order_pos n) hi, oscillation_reflect n (order_pos n) hi,
    negOne_reflect n hi]

private theorem negOne_pow_bounds (i : ℕ) : -1 ≤ (-1 : ℝ) ^ i ∧ (-1 : ℝ) ^ i ≤ 1 := by
  rcases Nat.even_or_odd i with he | ho
  · rw [he.neg_one_pow]; norm_num
  · rw [ho.neg_one_pow]; norm_num

private theorem order_den_pos (n : ℕ) : 0 < (order n : ℝ) - 1 := by
  rw [cast_order]
  have hn := Nat.cast_nonneg (α := ℝ) n
  linarith

private theorem denominator_cc (n : ℕ) :
    0 < (order n : ℝ) - 1 ∧ (order n : ℝ) - 1 < (order n : ℝ) ^ 2 - 1 := by
  refine ⟨order_den_pos n, ?_⟩
  nlinarith [sq_nonneg ((order n : ℝ) - 1), order_den_pos n]

private theorem endpointFactor_pos (p i : ℕ) : 0 < endpointFactor p i := by
  unfold endpointFactor; split <;> norm_num

private theorem endpointFactor_le_one (p i : ℕ) : endpointFactor p i ≤ 1 := by
  unfold endpointFactor; split <;> norm_num

private theorem weight_bounds (n : ℕ) (D : ℝ) (i : ℕ) (hD : (order n : ℝ) - 1 ≤ D) :
    0 ≤ weight n D i ∧ weight n D i ≤ 2 / order n := by
  have hdpos := order_den_pos n
  have hDpos := hdpos.trans_le hD
  have hrec := one_div_le_one_div_of_le hdpos hD
  have horder : (0 : ℝ) < order n := by exact_mod_cast order_pos n
  obtain ⟨hneg, hpos⟩ := oscillation_bounds n (order n) i
  rw [sum_amp] at hneg hpos
  obtain ⟨haltlo, halthi⟩ := negOne_pow_bounds i
  have hbLo := div_le_div_of_nonneg_right haltlo hDpos.le
  have hbHi := div_le_div_of_nonneg_right halthi hDpos.le
  have hlo : 0 ≤ 1 - oscillation n (order n) i - (-1 : ℝ) ^ i / D := by linarith
  have hhi : 1 - oscillation n (order n) i - (-1 : ℝ) ^ i / D ≤ 2 := by
    rw [neg_div] at hbLo
    linarith
  unfold weight
  exact ⟨mul_nonneg (div_pos (endpointFactor_pos _ _) horder).le hlo,
    calc _ ≤ (1 / (order n : ℝ)) * 2 :=
          mul_le_mul (div_le_div_of_nonneg_right (endpointFactor_le_one _ _) horder.le)
            hhi hlo (div_pos one_pos horder).le
         _ = _ := by ring⟩

theorem fejer_bounds (n i : ℕ) : 0 ≤ fejer n i ∧ fejer n i ≤ 2 / order n :=
  weight_bounds n _ i le_rfl

theorem clenshawCurtis_bounds (n i : ℕ) :
    0 < clenshawCurtis n i ∧ clenshawCurtis n i ≤ 2 / order n := by
  obtain ⟨hd0, hdlt⟩ := denominator_cc n
  refine ⟨?_, (weight_bounds n _ i hdlt.le).2⟩
  have horder : (0 : ℝ) < order n := by exact_mod_cast order_pos n
  have hrec := one_div_lt_one_div_of_lt hd0 hdlt
  have hb := div_le_div_of_nonneg_right (negOne_pow_bounds i).2 (hd0.trans hdlt).le
  have hc := (oscillation_bounds n (order n) i).2
  rw [sum_amp] at hc
  unfold clenshawCurtis weight
  exact mul_pos (div_pos (endpointFactor_pos _ _) horder) (by linarith)

theorem fejer_endpoint_zero (n : ℕ) : fejer n 0 = 0 ∧ fejer n (order n) = 0 := by
  have h : fejer n 0 = 0 := by
    unfold fejer weight
    simp [oscillation, angle, sum_amp]
  exact ⟨h, by
    have he := weight_reflect n ((order n : ℝ) - 1) (i := 0) (Nat.zero_le _)
    rw [Nat.sub_zero] at he
    change fejer n (order n) = fejer n 0 at he
    exact he.trans h⟩

/-- The Fejér endpoint formula is zero, but every actual interior mass is positive. -/
theorem fejer_pos_interior {n i : ℕ} (hn : 0 < n) (hi0 : 0 < i) (hip : i < order n) :
    0 < fejer n i := by
  have hp : (0 : ℝ) < order n := by exact_mod_cast order_pos n
  have hi : (0 : ℝ) < i := by exact_mod_cast hi0
  have hpi : (i : ℝ) < order n := by exact_mod_cast hip
  have hangle0 : 0 < angle (order n) i := div_pos (mul_pos hi Real.pi_pos) hp
  have hanglep : angle (order n) i < Real.pi := by
    apply (div_lt_iff₀ hp).2
    calc _ < (order n : ℝ) * Real.pi := mul_lt_mul_of_pos_right hpi Real.pi_pos
         _ = _ := mul_comm _ _
  have hc : Real.cos (2 * angle (order n) i) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun he => ?_
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.pi_pos] : -(2 * Real.pi) < 2 * angle (order n) i)
      (by linarith : 2 * angle (order n) i < 2 * Real.pi)).1 he
    linarith
  have hos : oscillation n (order n) i < ∑ j ∈ range n, amp j := by
    unfold oscillation
    apply sum_lt_sum
    · intro j _
      conv_rhs => rw [← mul_one (amp j)]
      exact mul_le_mul_of_nonneg_left (Real.cos_le_one _) (amp_pos j).le
    · refine ⟨0, mem_range.2 hn, ?_⟩
      conv_rhs => rw [← mul_one (amp 0)]
      apply mul_lt_mul_of_pos_left _ (amp_pos 0)
      simpa using hc
  rw [sum_amp] at hos
  have hhalt := div_le_div_of_nonneg_right (negOne_pow_bounds i).2 (order_den_pos n).le
  unfold fejer weight
  exact mul_pos (div_pos (endpointFactor_pos _ _) hp) (by linarith)

/-- Trapezoidal cosine sum with half weights at both endpoint samples. -/
def trapezoid (p : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (p + 1), endpointFactor p i * f i

theorem trapezoid_eq {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ) :
    trapezoid p f = (∑ i ∈ range p, f i) - f 0 / 2 + f p / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  unfold trapezoid
  rw [sum_range_succ, sum_range_succ' (fun i => endpointFactor (n + 1) i * f i),
      sum_range_succ' f]
  have h : ∑ i ∈ range n, endpointFactor (n + 1) (i + 1) * f (i + 1) =
      ∑ i ∈ range n, f (i + 1) := by
    refine sum_congr rfl (fun i hi => ?_)
    have hi' : i < n := mem_range.mp hi
    simp [endpointFactor, hi'.ne]
  rw [h]
  simp only [endpointFactor, or_true, true_or, ite_true]
  ring

@[simp] theorem trapezoid_one {p : ℕ} (hp : 0 < p) :
    trapezoid p (fun _ => 1) = p := by
  rw [trapezoid_eq hp]
  simp [sum_const, nsmul_eq_mul]

theorem trapezoid_linear (p : ℕ) (c : ℝ) (g h : ℕ → ℝ) :
    trapezoid p (fun i => g i - c * h i) = trapezoid p g - c * trapezoid p h := by
  unfold trapezoid
  simp_rw [mul_sub, mul_left_comm (endpointFactor p _) c, sum_sub_distrib, ← mul_sum]

/-- All nonzero modes through 2p-1 vanish in the trapezoidal angular sum.
Proved by discrete sine telescoping, before polynomial exactness is used. -/
theorem trapezoid_cos_zero {p k : ℕ} (hp : 0 < p) (hk0 : 0 < k) (hk : k < 2 * p) :
    trapezoid p (fun i => Real.cos ((k : ℝ) * angle p i)) = 0 := by
  let a : ℝ := k * Real.pi / p
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk' : (k : ℝ) < 2 * p := by exact_mod_cast hk
  have hpa : (p : ℝ) * a = (k : ℝ) * Real.pi := by
    dsimp [a]
    field_simp
  have ha0 : 0 < a / 2 := div_pos (div_pos (mul_pos hkr Real.pi_pos) hpr) (by norm_num)
  have haπ : a / 2 < Real.pi := by
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    dsimp [a]
    apply (div_lt_iff₀ hpr).2
    nlinarith only [mul_lt_mul_of_pos_right hk' Real.pi_pos]
  have hs : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi ha0 haπ
  have ha (i : ℕ) : (k : ℝ) * angle p i = i * a := by
    dsimp [angle, a]
    ring
  simp_rw [ha]
  have htel : (2 * Real.sin (a / 2)) * ∑ i ∈ range p, Real.cos ((i : ℝ) * a) =
      (1 - (-1 : ℝ) ^ k) * Real.sin (a / 2) := by
    rw [mul_sum]
    calc
      _ = ∑ i ∈ range p, (Real.sin (((i : ℝ) + 1 - 1 / 2) * a) -
          Real.sin (((i : ℝ) - 1 / 2) * a)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Real.sin_sub_sin,
          show ((((i : ℝ) + 1 - 1 / 2) * a - ((i : ℝ) - 1 / 2) * a) / 2) = a / 2 by ring,
          show ((((i : ℝ) + 1 - 1 / 2) * a + ((i : ℝ) - 1 / 2) * a) / 2) = i * a by ring]
      _ = Real.sin (((p : ℝ) - 1 / 2) * a) - Real.sin (((0 : ℕ) - (1 / 2 : ℝ)) * a) := by
        simpa only [Nat.cast_succ] using
          sum_range_sub (fun i => Real.sin (((i : ℝ) - 1 / 2) * a)) p
      _ = _ := by
        rw [show ((p : ℝ) - 1 / 2) * a = (p : ℝ) * a + -(a / 2) by ring,
          hpa, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_neg,
          Nat.cast_zero, show (0 - 1 / 2 : ℝ) * a = -(a / 2) by ring, Real.sin_neg]
        ring
  have hsum : ∑ i ∈ range p, Real.cos ((i : ℝ) * a) = (1 - (-1 : ℝ) ^ k) / 2 := by
    apply (mul_right_inj' hs.ne').1
    linear_combination htel / 2
  rw [trapezoid_eq hp, hsum, hpa, Real.cos_nat_mul_pi]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
  ring

theorem trapezoid_negOne_zero {p : ℕ} (hp : 0 < p) :
    trapezoid p (fun i => (-1 : ℝ) ^ i) = 0 := by
  convert trapezoid_cos_zero (k := p) hp hp (by omega) using 2
  funext i
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show (p : ℝ) * angle p i = (i : ℝ) * Real.pi by unfold angle; field_simp, Real.cos_nat_mul_pi]

theorem trapezoid_oscillation_zero (n : ℕ) :
    trapezoid (order n) (oscillation n (order n)) = 0 := by
  simp only [trapezoid, oscillation, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  have hjn : j < n := mem_range.mp hj
  have hmode0 : 0 < 2 * (j + 1) := by omega
  have hmode : 2 * (j + 1) < 2 * order n := by unfold order; omega
  simp_rw [mul_left_comm (endpointFactor (order n) _) (amp j), ← mul_sum]
  have h := trapezoid_cos_zero (order_pos n) hmode0 hmode
  unfold trapezoid at h
  push_cast at h
  rw [h, mul_zero]

/-- Both actual weight formulas integrate constants exactly. Fejér endpoints
can be retained in the sum since their weights have been proved to vanish. -/
theorem weight_mass_one (n : ℕ) (D : ℝ) :
    (∑ i ∈ range (order n + 1), weight n D i) = 1 := by
  have hp : (0 : ℝ) < order n := by exact_mod_cast order_pos n
  have hh (i : ℕ) :
      weight n D i = (order n : ℝ)⁻¹ * (endpointFactor (order n) i *
        (1 - oscillation n (order n) i - D⁻¹ * (-1 : ℝ) ^ i)) := by
    rw [weight]
    ring
  simp_rw [hh]
  rw [← mul_sum]
  change (order n : ℝ)⁻¹ * trapezoid (order n)
    (fun i => 1 - oscillation n (order n) i - D⁻¹ * (-1 : ℝ) ^ i) = 1
  rw [trapezoid_linear, show (fun i => 1 - oscillation n (order n) i) =
      (fun i => 1 - 1 * oscillation n (order n) i) by funext; rw [one_mul],
    trapezoid_linear, trapezoid_one (order_pos n), trapezoid_oscillation_zero,
    trapezoid_negOne_zero (order_pos n)]
  simp [hp.ne']

/-- Central symmetry combines with exact mass one to integrate the
first power of the node exactly. -/
theorem weight_first_moment (n : ℕ) (D : ℝ) :
    (∑ i ∈ range (order n + 1), weight n D i * node (order n) i) = 1 / 2 := by
  let p := order n
  have hp : 0 < p := order_pos n
  have h := sum_range_reflect (fun i => weight n D i * node p i) (p + 1)
  simp only [Nat.add_sub_cancel] at h
  have hrs : ∑ i ∈ range (p + 1), weight n D (p - i) * node p (p - i) =
      ∑ i ∈ range (p + 1), weight n D i * (1 - node p i) := by
    refine sum_congr rfl fun i hi => ?_
    have hip : i ≤ p := by have := mem_range.mp hi; omega
    rw [node_reflect hp hip, weight_reflect n D hip]
  rw [hrs] at h
  simp_rw [mul_sub, mul_one, sum_sub_distrib] at h
  change (∑ i ∈ range (order n + 1), weight n D i) -
      (∑ i ∈ range (p + 1), weight n D i * node p i) =
      ∑ i ∈ range (p + 1), weight n D i * node p i at h
  rw [weight_mass_one] at h
  exact (by linarith [h])

theorem fejer_sqMass (n : ℕ) :
    (∑ i ∈ range (order n + 1), fejer n i ^ 2) ≤ 2 / order n := by
  calc
    _ ≤ ∑ i ∈ range (order n + 1), fejer n i * (2 / order n) := by
      apply sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (fejer_bounds n i).2 (fejer_bounds n i).1
    _ = _ := by
      rw [← sum_mul, show ∑ i ∈ range (order n + 1), fejer n i = 1 from weight_mass_one n _,
        one_mul]

theorem clenshawCurtis_sqMass (n : ℕ) :
    (∑ i ∈ range (order n + 1), clenshawCurtis n i ^ 2) ≤ 2 / order n := by
  calc
    _ ≤ ∑ i ∈ range (order n + 1), clenshawCurtis n i * (2 / order n) := by
      apply sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (clenshawCurtis_bounds n i).2
        (clenshawCurtis_bounds n i).1.le
    _ = _ := by
      rw [← sum_mul, show ∑ i ∈ range (order n + 1), clenshawCurtis n i = 1 from
        weight_mass_one n _, one_mul]

theorem trapezoid_add (p : ℕ) (f g : ℕ → ℝ) :
    trapezoid p (fun i => f i + g i) = trapezoid p f + trapezoid p g := by
  simp only [trapezoid, mul_add, sum_add_distrib]

theorem trapezoid_mul (p : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    trapezoid p (fun i => c * f i) = c * trapezoid p f := by
  simp only [trapezoid, mul_left_comm (endpointFactor p _) c, ← mul_sum]

theorem cos_mode_order {p : ℕ} (hp : 0 < p) (i : ℕ) :
    Real.cos ((p : ℝ) * angle p i) = (-1) ^ i := by
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show (p : ℝ) * angle p i = (i : ℝ) * Real.pi by unfold angle; field_simp, Real.cos_nat_mul_pi]

/-- Product-to-sum identity for natural frequencies with the larger mode first. -/
theorem cos_mode_mul {k l : ℕ} (hkl : l ≤ k) (t : ℝ) :
    Real.cos ((k : ℝ) * t) * Real.cos ((l : ℝ) * t) =
      (1 / 2) * (Real.cos (((k+l : ℕ) : ℝ) * t) + Real.cos (((k-l : ℕ) : ℝ) * t)) := by
  push_cast [Nat.cast_sub hkl]
  rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

/-- Orthogonality on the endpoints-included grid for distinct modes in 0,…,p. -/
theorem cos_mode_ortho {p k l : ℕ} (hk : k ≤ p) (hl : l ≤ p) (hne : k ≠ l) :
    trapezoid p (fun i => Real.cos ((k : ℝ) * angle p i) *
      Real.cos ((l : ℝ) * angle p i)) = 0 := by
  have hp : 0 < p := by omega
  have aux {a b : ℕ} (hab : b < a) (ha : a ≤ p) :
      trapezoid p (fun i => Real.cos ((a : ℝ) * angle p i) *
        Real.cos ((b : ℝ) * angle p i)) = 0 := by
    simp_rw [cos_mode_mul hab.le]
    rw [trapezoid_mul, trapezoid_add,
      trapezoid_cos_zero hp (k := a + b) (by omega) (by omega),
      trapezoid_cos_zero hp (k := a - b) (by omega) (by omega)]
    ring
  obtain h | h : l < k ∨ k < l := by omega
  · exact aux h hk
  · simp_rw [mul_comm (Real.cos ((k : ℝ) * angle p _))]
    exact aux h hl

/-- Squared norm of a cosine mode: divide by p to get the manuscript's [1/2,1]. -/
theorem cos_mode_norm_sq {p k : ℕ} (hp : 0 < p) (hk : k ≤ p) :
    trapezoid p (fun i => Real.cos ((k : ℝ) * angle p i) ^ 2) =
      if k = 0 ∨ k = p then (p : ℝ) else (p : ℝ) / 2 := by
  by_cases hk0 : k = 0
  · subst k
    simpa using trapezoid_one hp
  by_cases hkp : k = p
  · subst k
    simp only [or_true, ite_true, cos_mode_order hp]
    have h (i : ℕ) : ((-1 : ℝ) ^ i) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    simpa only [h] using trapezoid_one hp
  simp only [ite_eq_right (not_or.mpr ⟨hk0, hkp⟩)]
  simp_rw [pow_two, cos_mode_mul (le_rfl : k ≤ k), Nat.sub_self,
    Nat.cast_zero, zero_mul, Real.cos_zero]
  rw [trapezoid_mul, trapezoid_add,
    trapezoid_cos_zero hp (k := k + k) (by omega) (by omega), trapezoid_one hp]
  ring

/-- The degree-p mode has reflection sign (-1)^p, and the same holds
at every frequency. This is the exact parity used for degree p+1. -/
theorem cos_mode_reflect {p i : ℕ} (hp : 0 < p) (hi : i ≤ p) (k : ℕ) :
    Real.cos ((k : ℝ) * angle p (p - i)) =
      (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * angle p i) := by
  rw [angle_reflect hp hi, mul_sub, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi,
    zero_mul, add_zero]

def cosineMoment (n : ℕ) (D : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (order n + 1), weight n D i * Real.cos ((k : ℝ) * angle (order n) i)

/-- Recovers the symmetry extension at frequency p+1, and in fact for all odd modes. -/
theorem cosineMoment_odd (n : ℕ) (D : ℝ) {k : ℕ} (hk : Odd k) :
    cosineMoment n D k = 0 := by
  unfold cosineMoment
  have hr := sum_range_reflect
    (fun i => weight n D i * Real.cos ((k : ℝ) * angle (order n) i)) (order n + 1)
  simp only [Nat.add_sub_cancel] at hr
  have h := calc
    ∑ i ∈ range (order n + 1), weight n D (order n - i) *
        Real.cos ((k : ℝ) * angle (order n) (order n - i))
        = ∑ i ∈ range (order n + 1), -(weight n D i *
          Real.cos ((k : ℝ) * angle (order n) i)) := by
          refine sum_congr rfl fun i hi => ?_
          have hi' : i ≤ order n := by have := mem_range.mp hi; omega
          rw [weight_reflect n D hi', cos_mode_reflect (order_pos n) hi', hk.neg_one_pow,
            neg_one_mul, mul_neg]
    _ = -(∑ i ∈ range (order n + 1), weight n D i *
      Real.cos ((k : ℝ) * angle (order n) i)) := sum_neg_distrib _
  rw [h] at hr
  linarith

theorem trapezoid_oscillation_mode (n p k : ℕ) :
    trapezoid p (fun i => oscillation n p i * Real.cos ((k : ℝ) * angle p i)) =
      ∑ j ∈ range n, amp j * trapezoid p
        (fun i => Real.cos ((2 * (j + 1 : ℝ)) * angle p i) *
          Real.cos ((k : ℝ) * angle p i)) := by
  simp only [trapezoid, oscillation, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun i _ => ?_
  ring

theorem cosineMoment_eq (n : ℕ) (D : ℝ) (k : ℕ) :
    cosineMoment n D k = (order n : ℝ)⁻¹ *
      (trapezoid (order n) (fun i => Real.cos ((k : ℝ) * angle (order n) i)) -
        trapezoid (order n) (fun i => oscillation n (order n) i *
          Real.cos ((k : ℝ) * angle (order n) i)) -
        D⁻¹ * trapezoid (order n) (fun i => Real.cos ((order n : ℝ) * angle (order n) i) *
          Real.cos ((k : ℝ) * angle (order n) i))) := by
  let p := order n
  let f : ℕ → ℝ := fun i => Real.cos ((k : ℝ) * angle p i)
  have hf (i : ℕ) : weight n D i * f i = (p : ℝ)⁻¹ * (endpointFactor p i *
      (f i - 1 * (oscillation n p i * f i) -
        D⁻¹ * (Real.cos ((p : ℝ) * angle p i) * f i))) := by
    rw [cos_mode_order (show 0 < p from order_pos n)]
    unfold weight
    ring
  change (∑ i ∈ range (p + 1), weight n D i * f i) = _
  simp_rw [hf]
  rw [← mul_sum]
  change ((p : ℝ)⁻¹ * trapezoid p (fun i => f i - 1 * (oscillation n p i * f i) -
    D⁻¹ * (Real.cos ((p : ℝ) * angle p i) * f i))) = _
  rw [trapezoid_linear, trapezoid_linear, one_mul]

/-- All even nonterminal cosine moments of both rules, in the original
frequency convention. The coefficient -1/(4(j+1)^2 - 1) agrees with the
cosine moment of uniform measure on [0,1]. -/
theorem cosineMoment_even_lt {n j : ℕ} (hj : j < n) (D : ℝ) :
    cosineMoment n D (2 * (j + 1)) = -(amp j) / 2 := by
  let p := order n
  let k : ℕ := 2 * (j + 1)
  have hp : 0 < p := order_pos n
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hk0 : 0 < k := by unfold k; omega
  have hkp : k < p := by unfold k p order; omega
  change cosineMoment n D k = _
  rw [cosineMoment_eq, trapezoid_cos_zero hp hk0 (by omega),
    cos_mode_ortho p.le_refl hkp.le hkp.ne', mul_zero, sub_zero,
    trapezoid_oscillation_mode]
  have hr : (∑ j' ∈ range n, amp j' * trapezoid p
        (fun i => Real.cos ((2 * (j' + 1 : ℝ)) * angle p i) *
          Real.cos ((k : ℝ) * angle p i))) = amp j * ((p : ℝ) / 2) := by
    rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
    · have hmid := cos_mode_norm_sq hp hkp.le
      simp only [ite_eq_right (not_or.mpr ⟨hk0.ne',hkp.ne⟩)] at hmid
      simpa only [k, Nat.cast_mul, Nat.cast_two, Nat.cast_add, Nat.cast_one, pow_two] using
        congrArg (fun q : ℝ => amp j * q) hmid
    · intro j' hj' hne
      have hj'n := mem_range.mp hj'
      have h := cos_mode_ortho (show 2 * (j' + 1) ≤ p by unfold p order; omega)
          hkp.le (show 2 * (j' + 1) ≠ k by unfold k; omega)
      simpa only [Nat.cast_mul, Nat.cast_two, Nat.cast_add, Nat.cast_one, h, mul_zero] using
        congrArg (fun q : ℝ => amp j' * q) h
  change (p : ℝ)⁻¹ * (0 - (∑ j' ∈ range n, amp j' * trapezoid p
       (fun i => Real.cos ((2 * (j' + 1 : ℝ)) * angle p i) *
         Real.cos ((k : ℝ) * angle p i)))) = _
  rw [hr]
  field_simp
  ring

/-- At frequency p the two rules differ precisely in the last denominator. -/
theorem cosineMoment_top (n : ℕ) (D : ℝ) :
    cosineMoment n D (order n) = -D⁻¹ := by
  let p := order n
  have hp : 0 < p := order_pos n
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hcos := cos_mode_norm_sq hp (le_refl p)
  simp only [or_true, ite_true, pow_two] at hcos
  rw [cosineMoment_eq, trapezoid_cos_zero hp hp (by omega), hcos, trapezoid_oscillation_mode]
  have hz : (∑ j ∈ range n, amp j * trapezoid p
        (fun i => Real.cos ((2 * (j + 1 : ℝ)) * angle p i) *
          Real.cos ((p : ℝ) * angle p i))) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hjn := mem_range.mp hj
    have hjp : 2 * (j + 1) < p := by unfold p order; omega
    have h := cos_mode_ortho hjp.le (le_refl p) hjp.ne
    simpa only [Nat.cast_mul, Nat.cast_two, Nat.cast_add, Nat.cast_one, mul_zero] using
      congrArg (fun q : ℝ => amp j * q) h
  change (p : ℝ)⁻¹ * (0 - (∑ j ∈ range n, amp j * trapezoid p
       (fun i => Real.cos ((2 * (j + 1 : ℝ)) * angle p i) *
         Real.cos ((p : ℝ) * angle p i))) - D⁻¹ * p) = _
  rw [hz]
  field_simp
  ring

end

end ColdStartV13.Quadrature
