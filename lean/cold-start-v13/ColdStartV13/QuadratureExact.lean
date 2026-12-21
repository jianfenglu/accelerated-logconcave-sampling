import ColdStartV13.Quadrature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exactness of the two cosine-weight quadratures on [0,1]

Cold-start v13 §4: compare the actual discrete cosine moments with shifted
Chebyshev moments for Lebesgue measure on [0,1]. This is analytic-polynomial
reproduction, not an Appendix A quadrature-error or stability bound.
-/

namespace ColdStartV13.QuadratureExact

open ColdStartV13.Quadrature
open Finset MeasureTheory Polynomial Polynomial.Chebyshev

noncomputable section

def shiftedNode (t : ℝ) : ℝ := (1 - Real.cos t) / 2

def angularMoment (k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) * (Real.sin t / 2)

private theorem integral_sin_freq {f : ℝ} (hf : f ≠ 0) :
    (∫ t in (0 : ℝ)..Real.pi, Real.sin (f * t)) = (1 - Real.cos (f * Real.pi)) / f := by
  have hc : Continuous (fun t : ℝ => Real.sin (f * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hd (t : ℝ) :
      HasDerivAt (fun u : ℝ => -Real.cos (f * u) / f) (Real.sin (f * t)) t := by
    have h := (((Real.hasDerivAt_cos (f * t)).comp t
      ((hasDerivAt_id t).const_mul f)).neg.div_const f)
    convert h using 1 <;> simp [Function.comp_def, hf]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  simp only [mul_zero, Real.cos_zero]
  ring

private theorem angularMoment_split (k : ℕ) :
    angularMoment k =
      (1 / 4) * ((∫ t in (0 : ℝ)..Real.pi, Real.sin ((1+(k : ℝ))*t)) +
        (∫ t in (0 : ℝ)..Real.pi, Real.sin ((1-(k : ℝ))*t))) := by
  unfold angularMoment
  have h (t : ℝ) : Real.cos ((k : ℝ)*t) * (Real.sin t / 2) =
      (1 / 4) * (Real.sin ((1+(k : ℝ))*t) + Real.sin ((1-(k : ℝ))*t)) := by
    simp only [add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [h, intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_add]
  all_goals
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

theorem angularMoment_eq {k : ℕ} (hk : k ≠ 1) :
    angularMoment k = (1 + (-1 : ℝ)^k) / (2 * (1 - (k : ℝ)^2)) := by
  have hk' : (k : ℝ) ≠ 1 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hplus : 1 + (k : ℝ) ≠ 0 := by linarith
  have hminus : 1 - (k : ℝ) ≠ 0 := sub_ne_zero.mpr hk'.symm
  have hsquare : 1 - (k : ℝ)^2 ≠ 0 := by
    rw [show 1 - (k : ℝ)^2 = (1 + k)*(1-k) by ring]
    exact mul_ne_zero hplus hminus
  rw [angularMoment_split, integral_sin_freq hplus, integral_sin_freq hminus]
  simp only [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub, Real.cos_nat_mul_pi,
    Real.sin_pi, Real.cos_pi, zero_mul, sub_zero, add_zero, neg_one_mul]
  field_simp
  ring

theorem angularMoment_one : angularMoment 1 = 0 := by
  rw [angularMoment_split]
  norm_num only [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, sub_self, zero_mul, Real.sin_zero]
  rw [integral_sin_freq (by norm_num : (2 : ℝ) ≠ 0)]
  rw [show (2 : ℝ) * Real.pi = ((2 : ℕ) : ℝ) * Real.pi by norm_num,
    Real.cos_nat_mul_pi]
  norm_num

theorem angularMoment_zero : angularMoment 0 = 1 := by
  rw [angularMoment_eq (by decide : (0 : ℕ) ≠ 1)]
  norm_num

theorem angularMoment_odd {k : ℕ} (h : Odd k) : angularMoment k = 0 := by
  by_cases hk : k = 1
  · simpa only [hk] using angularMoment_one
  · rw [angularMoment_eq hk, h.neg_one_pow, add_neg_cancel, zero_div]

theorem angularMoment_even {k : ℕ} (h : Even k) (hk : k ≠ 0) :
    angularMoment k = -1 / ((k : ℝ)^2 - 1) := by
  have hk1 : k ≠ 1 := by intro he; subst k; norm_num at h
  have hk1' : (k : ℝ) ≠ 1 := by exact_mod_cast hk1
  have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hplus : (k : ℝ) + 1 ≠ 0 := by linarith
  have hsquare : (k : ℝ)^2 - 1 ≠ 0 := by
    rw [show (k : ℝ)^2 - 1 = (k - 1)*(k+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hk1') hplus
  rw [angularMoment_eq hk1, h.neg_one_pow, show 1 - (k : ℝ)^2 = -((k : ℝ)^2-1) by ring]
  field_simp
  ring

theorem integrate_shifted_cosine (k : ℕ) :
    (∫ x in (0 : ℝ)..1, (Chebyshev.T ℝ (k : ℤ)).eval (1-2*x)) = angularMoment k := by
  let g : ℝ → ℝ := fun x => (Chebyshev.T ℝ (k : ℤ)).eval (1-2*x)
  have hg : Continuous g := (Polynomial.continuous _).comp (continuous_const.sub
    (continuous_const.mul continuous_id))
  have hd (t : ℝ) : HasDerivAt shiftedNode (Real.sin t/2) t := by
    unfold shiftedNode
    convert ((Real.hasDerivAt_cos t).const_sub 1).div_const 2 using 1
    ring
  have hs : Continuous (fun t : ℝ => Real.sin t/2) :=
    Real.continuous_sin.div_const 2
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi) (g := g)
    (fun t _ => hd t) hs.continuousOn hg
  have hg' (t : ℝ) : (g ∘ shiftedNode) t = Real.cos ((k : ℝ)*t) := by
    change (Chebyshev.T ℝ (k : ℤ)).eval (1-2*((1-Real.cos t)/2)) = _
    rw [show 1-2*((1-Real.cos t)/2) = Real.cos t by ring, Chebyshev.T_real_cos]
    norm_cast
  simp_rw [hg'] at h
  rw [show shiftedNode 0 = 0 by norm_num [shiftedNode],
    show shiftedNode Real.pi = 1 by norm_num [shiftedNode, Real.cos_pi]] at h
  exact h.symm

theorem cosineMoment_exact_before_top {n k : ℕ} (D : ℝ) (hk : k < order n) :
    cosineMoment n D k = angularMoment k := by
  by_cases hk0 : k = 0
  · subst k
    rw [angularMoment_zero]
    simpa [cosineMoment] using weight_mass_one n D
  rcases Nat.even_or_odd k with he | ho
  · rw [angularMoment_even he hk0]
    obtain ⟨j, hj⟩ := he
    have hj' : j - 1 < n := by unfold order at hk; omega
    have hk' : k = 2 * (j - 1 + 1) := by omega
    rw [hk', cosineMoment_even_lt hj', amp]
    push_cast
    ring
  · rw [cosineMoment_odd n D ho, angularMoment_odd ho]

theorem cosineMoment_exact_clenshawCurtis {n k : ℕ} (hk : k ≤ order n + 1) :
    cosineMoment n ((order n : ℝ)^2 - 1) k = angularMoment k := by
  rcases lt_trichotomy k (order n) with hlt | heq | hgt
  · exact cosineMoment_exact_before_top _ hlt
  · subst k
    have he : Even (order n) := ⟨n+1, by unfold order; omega⟩
    rw [cosineMoment_top, angularMoment_even he (order_pos n).ne']
    simp only [one_div, neg_div]
  · have he : k = order n + 1 := by omega
    have ho : Odd k := ⟨n+1, by unfold order at he; omega⟩
    rw [cosineMoment_odd _ _ ho, angularMoment_odd ho]

/-- A cosine mode evaluated at a node is the matching shifted Chebyshev value. -/
theorem eval_at_node (n k i : ℕ) :
    (Chebyshev.T ℝ (k : ℤ)).eval (1 - 2 * node (order n) i) =
      Real.cos ((k : ℝ) * angle (order n) i) := by
  rw [node, show 1-2*((1-Real.cos (angle (order n) i))/2) =
    Real.cos (angle (order n) i) by ring, Chebyshev.T_real_cos]
  norm_cast

def quadrature (n : ℕ) (D : ℝ) (P : ℝ[X]) : ℝ :=
  ∑ i ∈ range (order n + 1), weight n D i * P.eval (node (order n) i)

/-- Chebyshev span plus exactness of all relevant cosine moments imply
exact Lebesgue integration of the polynomial, with no extra assumptions. -/
theorem quadrature_eq_integral_of_moments {n m : ℕ} (D : ℝ) (P : ℝ[X])
    (hP : P.natDegree < m)
    (moments : ∀ k < m, cosineMoment n D k = angularMoment k) :
    quadrature n D P = ∫ x in (0 : ℝ)..1, P.eval x := by
  let A : ℝ[X] := C (1/2 : ℝ) - C (1/2 : ℝ) * X
  let Q := P.comp A
  have hA : A.natDegree ≤ 1 := by
    unfold A
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_mul_le ..).trans (by simp)
  have hQ : Q.natDegree < m := by
    have h₁ : Q.natDegree ≤ P.natDegree * A.natDegree := natDegree_comp_le
    have h₂ := Nat.mul_le_mul_left P.natDegree hA
    calc
      _ ≤ P.natDegree * A.natDegree := h₁
      _ ≤ P.natDegree := by simpa using h₂
      _ < m := hP
  have hmem : Q ∈ degreeLT ℝ m := by
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hQ)
  rw [← Sequence.span_degreeLT (chebyshevTsequence ℝ) (by simp),
    show Set.Iio m = (range m : Set ℕ) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, hcoeff⟩ := hmem
  have heval (x : ℝ) : P.eval x = ∑ k ∈ range m, c k *
      (Chebyshev.T ℝ (k : ℤ)).eval (1-2*x) := by
    have hq := congrArg (eval (1-2*x)) hcoeff.symm
    have ha : A.eval (1-2*x) = x := by simp [A]; ring
    simpa only [Q, eval_comp, ha, eval_finsetSum, eval_smul, smul_eq_mul, chebyshevTsequence] using hq
  unfold quadrature
  simp_rw [heval]
  simp_rw [mul_sum]
  rw [sum_comm, intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k hk
    have hmode := moments k (mem_range.mp hk)
    simp_rw [eval_at_node, mul_left_comm (weight n D _) (c k), ← mul_sum]
    rw [intervalIntegral.integral_const_mul, integrate_shifted_cosine]
    exact congrArg (fun q => c k * q) hmode
  · intro k _
    exact (continuous_const.mul ((Polynomial.continuous _).comp (continuous_const.sub
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _

/-- Fejér's second rule is exact through degree p-1. Endpoints have zero
weight, so the formula is exactly the interior rule from the manuscript. -/
theorem fejer_exact {n : ℕ} (P : ℝ[X]) (hP : P.natDegree < order n) :
    (∑ i ∈ range (order n + 1), fejer n i * P.eval (node (order n) i)) =
      ∫ x in (0 : ℝ)..1, P.eval x :=
  quadrature_eq_integral_of_moments _ P hP
    (fun _ hk => cosineMoment_exact_before_top _ hk)

/-- Clenshaw–Curtis is exact through degree p+1 for even order p. -/
theorem clenshawCurtis_exact {n : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ order n + 1) :
    (∑ i ∈ range (order n + 1), clenshawCurtis n i * P.eval (node (order n) i)) =
      ∫ x in (0 : ℝ)..1, P.eval x :=
  quadrature_eq_integral_of_moments _ P (Nat.lt_succ_of_le hP)
    (fun _ hk => cosineMoment_exact_clenshawCurtis (Nat.le_of_lt_succ hk))

end

end ColdStartV13.QuadratureExact
