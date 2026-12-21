import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite spectral entropy comparisons (cold-start-local-v13.tex, Appendix B)

The eigenbasis and eigenvalue data are inputs to the finite comparison.
The conditional OU path and the limit in the regularization parameter are
not needed by these lemmas and remain separate obligations.
-/

namespace ColdStartV13.SpectralEntropy

/-- Appendix B, lines 1949–1957: remove the dependence of the
position-adjoint constant on dimension, once the bootstrap inequality
has been proved with dimension-free coefficients. -/
theorem adjoint_bootstrap {C a b : ℝ} (hc : 0 ≤ C)
    (h : C ≤ a + b * Real.sqrt C) : C ≤ 2 * a + b ^ 2 := by
  have hsq := sq_nonneg (Real.sqrt C - b)
  rw [sub_sq, Real.sq_sqrt hc] at hsq
  linarith only [hsq, h]

/-- Appendix B, line 1986: scalar Klein estimate. Only the *second* input
needs regularization; `x = 0` is allowed with the usual entropy convention. -/
theorem klein_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ x * Real.log (x / y) - x + y := by
  rcases eq_or_lt_of_le hx with hx | hx
  · rw [← hx, Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hy.le, zero_mul,
        sub_zero, zero_add]
  have sx := Real.sqrt_pos.mpr hx
  have sy := Real.sqrt_pos.mpr hy
  have hlog := Real.log_le_sub_one_of_pos (div_pos sy sx)
  rw [Real.log_div sy.ne' sx.ne', Real.log_sqrt hy.le, Real.log_sqrt hx.le] at hlog
  have h₁ := mul_le_mul_of_nonneg_right hlog sx.le
  rw [sub_mul _ (1 : ℝ), div_mul_cancel₀ _ sx.ne', one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ sx.le
  rw [mul_assoc, ← sq, Real.sq_sqrt hx.le, sub_mul (Real.sqrt y), ← sq, Real.sq_sqrt hx.le] at h₂
  rw [sub_sq, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, Real.log_div hx.ne' hy.ne']
  linarith only [h₂]

/-- Appendix B, lines 1982–1986, in two eigenbases. P is the matrix of
squared overlaps of the bases. Its row and column sums are the only
orthogonality data needed after expansion. This proves the full finite
sum comparison, not the change of basis or the OU limit. -/
theorem klein_spectral {ι : Type*} [Fintype ι] (x y : ι → ℝ) (P : ι → ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 < y j)
    (hp : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1) :
    (∑ i, ∑ j, P i j * (Real.sqrt (x i) - Real.sqrt (y j)) ^ 2) ≤
      (∑ i, x i * Real.log (x i)) - (∑ j, y j * Real.log (y j)) -
      ∑ i, ∑ j, P i j * ((1 + Real.log (y j)) * (x i - y j)) := by
  have sum_rule (u v : ι → ℝ) (r : ι → ι → ℝ) :
      (∑ i, ∑ j, P i j * (u i - v j - r i j)) =
        (∑ i, u i) - (∑ j, v j) - ∑ i, ∑ j, P i j * r i j := by
    have hu : (∑ i, ∑ j, P i j * u i) = ∑ i, u i := by
      simp_rw [← Finset.sum_mul, hrow, one_mul]
    have hv : (∑ i, ∑ j, P i j * v j) = ∑ j, v j := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hcol, one_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, hu, hv]
  rw [← sum_rule (fun i => x i * Real.log (x i)) (fun j => y j * Real.log (y j))
    (fun i j => (1 + Real.log (y j)) * (x i - y j))]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (hp i j)
  have hk := klein_sqrt (hx i) (hy j)
  rcases eq_or_lt_of_le (hx i) with h | h
  · rw [← h, zero_mul] at hk
    rw [← h]
    linarith only [hk]
  rw [Real.log_div h.ne' (hy j).ne'] at hk
  linarith only [hk]

/-- Tangent bound for the scalar entropy, including the zero eigenvalue. -/
theorem entropy_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y * Real.log y + (1 + Real.log y) * (x - y) ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx with hx | hx
  · rw [← hx]; linarith only [hy]
  have h := le_trans (sq_nonneg _) (klein_sqrt hx.le hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith only [h]

/-- Appendix B, line 1991. Entropy of nonnegative eigenvalues of total
mass m is bounded below by m log(m/d). No positive lower bound on the
eigenvalues is assumed. -/
theorem entropy_lower {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i) * Real.log ((∑ i, x i) / Fintype.card ι) ≤
      ∑ i, x i * Real.log (x i) := by
  have hm : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  rcases eq_or_lt_of_le hm with h | h
  · have hzero (i : ι) : x i = 0 := by
      have hi := Finset.single_le_sum (f := x) (fun j _ => hx j) (Finset.mem_univ i)
      linarith only [hi, hx i, h]
    simp [hzero]
  let d : ℝ := Fintype.card ι
  let y := (∑ i, x i) / d
  have hd : 0 < d := by unfold d; positivity
  have hy : 0 < y := div_pos h hd
  have heq : d * y = ∑ i, x i := mul_div_cancel₀ _ hd.ne'
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => entropy_tangent (hx i) hy
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
  change d * (y * Real.log y) + (1 + Real.log y) * ((∑ i, x i) - d * y) ≤ _ at hsum
  rw [← mul_assoc, heq, sub_self, mul_zero, add_zero] at hsum
  exact hsum

/-- Appendix B, lines 1994–2000, with k = C v². The m = 0 case needs
neither division by the rank nor the entropy bound at rank zero. -/
theorem spectral_tail {d m k b : ℝ} (hd : 0 < d) (hm : 0 ≤ m) (hk : 0 < k)
    (hprice : 0 < m → b * m ≤ m + k * m * Real.log (d / m)) :
    m ≤ d * Real.exp (-(b - 1) / k) := by
  rcases eq_or_lt_of_le hm with hm | hm
  · rw [← hm]; positivity
  have hnorm : (b - 1) / k ≤ Real.log (d / m) := by
    rw [div_le_iff₀ hk]
    apply le_of_mul_le_mul_right _ hm
    linarith only [hprice hm]
  rw [← Real.log_le_log_iff hm (by positivity),
    Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div]
  rw [Real.log_div hd.ne' hm.ne'] at hnorm
  linarith only [hnorm]

end ColdStartV13.SpectralEntropy
