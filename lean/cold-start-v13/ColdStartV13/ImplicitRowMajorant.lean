import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Scalar implicit-jet majorant in v13 Appendix A

The source inequality for normalized positive Taylor coefficients is
(M \preceq α \sum_{l\ge 1} (2(X+M))^l), with (α=aL₀).
What follows proves the resulting coefficient bound with the actual
radius 1/8.  The nonlinear Taylor recursion for the spatial force
still has to be justified by the corresponding split and tested-slot
Fréchet chain rule.
-/

namespace ColdStartV13.ImplicitRowMajorant

open Polynomial Finset
noncomputable section

private abbrev P := Polynomial ℝ

/-- Truncation to positive degrees at most `n`. -/
def trunc (c : ℕ → ℝ) (n : ℕ) : P :=
  ∑ i ∈ range n, monomial (i+1) (c (i+1))

/-- Evaluation of the finite positive Taylor truncation. -/
theorem trunc_eval (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (trunc c n).eval x = ∑ i ∈ range n, c (i+1) * x^(i+1) := by
  simp [trunc, eval_finsetSum]

private def coeffNonneg (p : P) : Prop := ∀ k, 0 ≤ p.coeff k

private def coeffLE (p q : P) : Prop := ∀ k, p.coeff k ≤ q.coeff k

private theorem trunc_nonneg {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    coeffNonneg (trunc c n) := by
  intro k
  simp only [trunc, finsetSum_coeff, coeff_monomial]
  exact sum_nonneg (fun i _ => by split <;> simp_all)

private theorem trunc_mono {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) {m n : ℕ} (h : m ≤ n) :
    coeffLE (trunc c m) (trunc c n) := by
  intro k
  simp only [trunc, finsetSum_coeff, coeff_monomial]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => by split <;> simp_all)

private theorem coeffMul_nonneg {p q : P} (hp : coeffNonneg p) (hq : coeffNonneg q) :
    coeffNonneg (p*q) := by
  intro i
  rw [coeff_mul]
  exact sum_nonneg (fun k _ => mul_nonneg (hp k.1) (hq k.2))

private theorem coeffMul_mono {p q p' q' : P} (hp : coeffNonneg p) (hq : coeffNonneg q)
    (hpp : coeffLE p p') (hqq : coeffLE q q') : coeffLE (p*q) (p'*q') := by
  intro i
  rw [coeff_mul, coeff_mul]
  exact sum_le_sum (fun k _ => mul_le_mul (hpp k.1) (hqq k.2) (hq k.2) (le_trans (hp k.1) (hpp k.1)))

private theorem coeffPow_nonneg {p : P} (hp : coeffNonneg p) (j : ℕ) :
    coeffNonneg (p^j) := by
  induction j with
  | zero => intro i; simp only [pow_zero, coeff_one]; split <;> norm_num
  | succ j h => rw [pow_succ]; exact coeffMul_nonneg h hp

private theorem coeffPow_mono {p q : P} (hp : coeffNonneg p) (h : coeffLE p q) (j : ℕ) :
    coeffLE (p^j) (q^j) := by
  induction j with
  | zero => intro i; simp
  | succ j h' => rw [pow_succ, pow_succ]; exact coeffMul_mono (coeffPow_nonneg hp _) hp h' h

private def base (c : ℕ → ℝ) (n : ℕ) : P := C 2 * (X + trunc c n)

private theorem base_nonneg {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    coeffNonneg (base c n) := by
  intro k
  simp only [base, coeff_C_mul, coeff_add]
  apply mul_nonneg (by norm_num)
  apply add_nonneg _ (trunc_nonneg hc n k)
  rw [coeff_X]
  split <;> norm_num

private theorem base_mono {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) {m n : ℕ} (hmn : m ≤ n) :
    coeffLE (base c m) (base c n) := by
  intro k
  simp only [base, coeff_C_mul, coeff_add]
  gcongr
  exact trunc_mono hc hmn k

/-- Nonlinear terms, orders 2 through `n+1`, using only lower
coefficients of the series of order at most `n-1`. The extra power
of order `n+1` has zero coefficients through degree `n`. -/
def nonlinear (c : ℕ → ℝ) (n : ℕ) : P :=
  ∑ j ∈ range n, base c (n-1)^(j+2)

private theorem nonlinear_nonneg {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    coeffNonneg (nonlinear c n) := by
  intro k
  simp only [nonlinear, finsetSum_coeff]
  exact sum_nonneg (fun j _ => coeffPow_nonneg (base_nonneg hc _) _ k)

private theorem nonlinear_mono {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) {m n : ℕ} (hmn : m ≤ n) :
    coeffLE (nonlinear c m) (nonlinear c n) := by
  intro k
  simp only [nonlinear, finsetSum_coeff]
  calc
    _ ≤ ∑ j ∈ range m, (base c (n-1)^(j+2)).coeff k := by
      exact sum_le_sum (fun j _ => coeffPow_mono (base_nonneg hc _) (base_mono hc (Nat.sub_le_sub_right hmn _)) _ k)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hmn)
      (fun j _ _ => coeffPow_nonneg (base_nonneg hc _) _ k)

private theorem sum_coeff_eval_le {p : P} (hp : coeffNonneg p) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∑ i ∈ range n, p.coeff (i+1) * x^(i+1)) ≤ p.eval x := by
  have hsub : range (n+1) ⊆ range (max n p.natDegree + 1) := range_mono (by omega)
  have hs := sum_le_sum_of_subset_of_nonneg hsub
    (fun (i : ℕ) _ _ => mul_nonneg (hp i) (pow_nonneg hx i))
  rw [← eval_eq_sum_range' (show p.natDegree < max n p.natDegree + 1 by omega)] at hs
  rw [sum_range_succ'] at hs
  exact (le_add_of_nonneg_right (mul_nonneg (hp 0) (pow_nonneg hx 0))).trans hs

private theorem halfGeom (n : ℕ) : (∑ j ∈ range n, (1/2 : ℝ)^(j+2)) =
    (1/2 : ℝ) - (1/2 : ℝ)^(n+1) := by
  induction n with
  | zero => norm_num
  | succ n h =>
    rw [sum_range_succ, h]
    have hh : (1/2:ℝ)^(n+2) = (1/2:ℝ)^(n+1)*(1/2) := pow_succ _ _
    rw [hh]
    ring

private theorem nonlinear_eval_le {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    {α : ℝ} (hα : α ≤ 1/8) (n : ℕ)
    (h : (trunc c (n-1)).eval (1/8) ≤ α) : (nonlinear c n).eval (1/8) ≤ 1/2 := by
  have hC : 0 ≤ (trunc c (n-1)).eval (1/8) := by
    rw [trunc_eval]
    exact sum_nonneg (fun i _ => mul_nonneg (hc (i+1)) (by positivity))
  have hB : 0 ≤ 2*((1/8 : ℝ)+(trunc c (n-1)).eval (1/8)) := by positivity
  have hB' : 2*((1/8 : ℝ)+(trunc c (n-1)).eval (1/8)) ≤ 1/2 := by linarith
  simp only [nonlinear, eval_finsetSum, eval_pow, base, eval_mul, eval_C, eval_add, eval_X]
  calc
    _ ≤ ∑ j ∈ range n, (1/2:ℝ)^(j+2) :=
      sum_le_sum (fun j _ => pow_le_pow_left₀ hB hB' _)
    _ ≤ _ := by rw [halfGeom]; exact sub_le_self _ (by positivity)

/-- The exact positive scalar coefficient recurrence needed by the
appendix; the `2*c k` term is the linear self-dependence, not discarded. -/
def CoefficientRecursion (c : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ k, 0 < k →
    c k ≤ α * (2*(if k=1 then 1 else 0) + 2*c k + (nonlinear c k).coeff k)

private theorem sourceLinear_sum (x : ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), (if i+1=1 then (1:ℝ) else 0)*x^(i+1)) = x := by
  rw [sum_range_succ']
  simp

/-- Sharp 1/8 radius evaluation bound of the v13 scalar implicit row
majorant. It holds for every finite positive Taylor truncation, so does
not require an assumed convergence or a bound on an analytic solution. -/
theorem trunc_eval_le_of_recursion {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1/8) (hr : CoefficientRecursion c α) (n : ℕ) :
    (trunc c n).eval (1/8) ≤ α := by
  induction n with
  | zero => simpa [trunc] using hα
  | succ n ih =>
    let x : ℝ := 1/8
    let D := nonlinear c (n+1)
    let T := (trunc c (n+1)).eval x
    have hD : (D.eval x) ≤ 1/2 := nonlinear_eval_le hc hα' (n+1) (by simpa [x] using ih)
    have hE := (sum_coeff_eval_le (nonlinear_nonneg hc (n+1)) (x := x) (by positivity) (n+1)).trans hD
    have hw :
        (∑ i ∈ range (n+1), c (i+1)*x^(i+1)) ≤
          ∑ i ∈ range (n+1), (α*(2*(if i+1=1 then 1 else 0)+2*c (i+1)+ D.coeff (i+1)))*x^(i+1) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (hr (i+1) (Nat.succ_pos i)).trans (mul_le_mul_of_nonneg_left ?_ hα)
      gcongr
      exact nonlinear_mono hc (by simpa using (mem_range.mp hi : i < n+1)) (i+1)
    have hsum : T ≤ α*(2*x+2*T+(∑ i ∈ range (n+1), D.coeff (i+1)*x^(i+1))) := by
      dsimp [T]
      rw [trunc_eval]
      refine hw.trans_eq ?_
      calc
        _ = ∑ i ∈ range (n+1), α * (2*((if i+1=1 then 1 else 0)*x^(i+1))+
            2*(c (i+1)*x^(i+1))+D.coeff (i+1)*x^(i+1)) := by
          exact sum_congr rfl (fun i _ => by ring)
        _ = _ := by
          rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sourceLinear_sum]
    have hupper : T ≤ α*(2*x+2*T+1/2) :=
      hsum.trans (mul_le_mul_of_nonneg_left (add_le_add_right hE _) hα)
    have hT : 0 ≤ T := by
      dsimp [T]; rw [trunc_eval]
      exact sum_nonneg (fun i _ => mul_nonneg (hc (i+1)) (by positivity))
    have hmul := mul_le_mul_of_nonneg_right hα' hT
    change T ≤ α
    dsimp [x] at hupper
    nlinarith

/-- Individual normalized Taylor coefficients are bounded by
`a L₀ 8^k`, exactly the exponential factor in Appendix A's `row-bound`. -/
theorem coefficient_le_of_recursion {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1/8) (hr : CoefficientRecursion c α)
    {k : ℕ} (hk : 0 < k) : c k ≤ α*8^k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := trunc_eval_le_of_recursion hc hα hα' hr (i+1)
  rw [trunc_eval] at h
  have hsingle : c (i+1)*(1/8:ℝ)^(i+1) ≤ α :=
    (single_le_sum (s := range (i+1)) (f := fun j => c (j+1)*(1/8:ℝ)^(j+1))
      (fun j _ => mul_nonneg (hc (j+1)) (by positivity)) (mem_range.mpr (Nat.lt_succ_self i))).trans h
  rw [one_div, inv_pow, ← div_eq_mul_inv] at hsingle
  exact (div_le_iff₀ (by positivity)).mp hsingle

private theorem trunc_coeff_eq {c : ℕ → ℝ} {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (trunc c n).coeff k = c k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [trunc, finsetSum_coeff, coeff_monomial]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

private theorem trunc_succ (c : ℕ → ℝ) (n : ℕ) :
    trunc c (n+1) = trunc c n + monomial (n+1) (c (n+1)) := by
  simp only [trunc, sum_range_succ]

private theorem base_X_dvd (c : ℕ → ℝ) (n : ℕ) : (X : P) ∣ base c n := by
  rw [← pow_one (X : P), X_pow_dvd_iff]
  intro k hk
  have h0 : k = 0 := by omega
  subst k
  simp [base, trunc, finsetSum_coeff, coeff_monomial]

private theorem base_pow_high_coeff (c : ℕ → ℝ) (n : ℕ) {k j : ℕ} (hk : k < j) :
    (base c n^j).coeff k = 0 :=
  (X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (base_X_dvd c n) j)) k hk

private theorem base_pow_drop_top (c : ℕ → ℝ) (n j : ℕ) :
    (base c (n+1)^(j+2)).coeff (n+1) = (base c n^(j+2)).coeff (n+1) := by
  let p := base c (n+1)
  let q := base c n
  have hq : (X:P) ∣ q := base_X_dvd c n
  have hp : (X:P) ∣ p := base_X_dvd c (n+1)
  have hdiff : (X:P)^(n+1) ∣ p-q := by
    dsimp [p,q,base]
    rw [trunc_succ, C_mul_X_pow_eq_monomial.symm]
    use C (2*c (n+1))
    rw [C_mul]
    ring
  have hdiffpow : (X:P)^(n+1) ∣ p^(j+1)-q^(j+1) :=
    hdiff.trans (sub_dvd_pow_sub_pow _ _ _)
  have hqpow : (X:P) ∣ q^(j+1) :=
    hq.pow (Nat.succ_ne_zero j)
  have hmain : (X:P)^(n+2) ∣ p^(j+2)-q^(j+2) := by
    rw [show p^(j+2)-q^(j+2) =
      (p^(j+1)-q^(j+1))*p + q^(j+1)*(p-q) by rw [pow_succ p, pow_succ q]; ring]
    apply Dvd.dvd.add
    · rw [pow_succ]
      exact mul_dvd_mul hdiffpow hp
    · rw [pow_succ, mul_comm ((X:P)^(n+1))]
      exact mul_dvd_mul hqpow hdiff
  have h := (X_pow_dvd_iff.mp hmain) (n+1) (Nat.lt_succ_self _)
  rw [coeff_sub, sub_eq_zero] at h
  exact h

/-- Exact finite form of the source majorization
`M ⪯ α ∑_{j≥1} (2(X+M))^j`; only degrees up to `k` of `M`
and the first `k` summands can affect the coefficient of degree `k`. -/
def SourceRecursion (c : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ k, 0 < k → c k ≤ (C α * ∑ j ∈ range k, base c k^(j+1)).coeff k

/-- Checked removal of the top Taylor coefficient from all nonlinear
terms. This is the exact coefficient algebra in the source, not an
additional independent assumption about the nonlinear remainder. -/
theorem sourceRecursion_iff_coefficientRecursion (c : ℕ → ℝ) (α : ℝ) :
    SourceRecursion c α ↔ CoefficientRecursion c α := by
  have he (n : ℕ) :
      ((∑ j ∈ range (n+1), base c (n+1)^(j+1))).coeff (n+1) =
         2*(if n+1=1 then 1 else 0) + 2*c (n+1) + (nonlinear c (n+1)).coeff (n+1) := by
    rw [finsetSum_coeff, sum_range_succ']
    have htop : (base c n^(n+2)).coeff (n+1) = 0 :=
      base_pow_high_coeff c n (Nat.lt_succ_self _)
    have hnl : (nonlinear c (n+1)).coeff (n+1) =
        ∑ j ∈ range n, (base c (n+1)^((j+1)+1)).coeff (n+1) := by
      unfold nonlinear
      rw [Nat.add_sub_cancel, finsetSum_coeff, sum_range_succ, htop, add_zero]
      exact sum_congr rfl (fun j _ => (base_pow_drop_top c n j).symm)
    have hL : (base c (n+1)).coeff (n+1) = 2*((if n+1=1 then 1 else 0)+c (n+1)) := by
      simp [base, coeff_C_mul, coeff_add, coeff_X, trunc_coeff_eq (Nat.succ_pos n) le_rfl]
    rw [pow_one,hL, hnl]
    ring
  unfold SourceRecursion CoefficientRecursion
  constructor <;> intro h k hk
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hh := h (n+1) hk
    rwa [coeff_C_mul,he] at hh
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [coeff_C_mul,he]
    exact h (n+1) hk

/-- Source scalar majorization yields the coefficient constant without
a formal convergence assumption. -/
theorem coefficient_le_of_source {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1/8) (hr : SourceRecursion c α)
    {k : ℕ} (hk : 0 < k) : c k ≤ α*8^k :=
  coefficient_le_of_recursion hc hα hα' ((sourceRecursion_iff_coefficientRecursion c α).mp hr) hk


/-- Restore the manuscript normalization
`h^(k-1)·D(k)/(k!·b^k)` after the scalar coefficient estimate. -/
theorem unnormalized_bound_of_source {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k)
    {h b α : ℝ} (hh : 0 < h) (hb : 0 < b) (hα : 0 ≤ α) (hα' : α ≤ 1/8)
    (hs : SourceRecursion (fun k => h^(k-1)*D k/((k.factorial:ℝ)*b^k)) α)
    {k : ℕ} (hk : 0 < k) :
    D k ≤ α*(k.factorial:ℝ)*(8*b)^k/h^(k-1) := by
  have hn (k : ℕ) : 0 ≤ h^(k-1)*D k/((k.factorial:ℝ)*b^k) :=
    div_nonneg (mul_nonneg (pow_nonneg hh.le _) (hD k)) (by positivity)
  have H := coefficient_le_of_source hn hα hα' hs hk
  change h^(k-1)*D k/((k.factorial:ℝ)*b^k) ≤ α*8^k at H
  have H' := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ)*b^k)).mp H
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    D k * h^(k-1) = h^(k-1)*D k := mul_comm _ _
    _ ≤ _ := H'
    _ = _ := by rw [mul_pow]; ring

end
end ColdStartV13.ImplicitRowMajorant
