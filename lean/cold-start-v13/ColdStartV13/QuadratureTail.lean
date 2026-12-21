import ColdStartV13.QuadratureExact
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Univariate coefficient decay and quantitative Chebyshev tails

At fixed center/input, or with values in a real L² Hilbert space,
v13 Appendix A integrates an angular Fourier cosine coefficient and
then uses its repeated derivative identity. The smoothness/terminal
derivative bound are explicit inputs, not conclusions about the force
table. Absolute value and differentiated-mode convergence are proved
for the tails. Reconstructing the original function is exposed as a
separate cosine-series identity; no multidimensional interpolant bound
is asserted.
-/

namespace ColdStartV13.QuadratureTail

open ColdStartV13.QuadratureExact
open Set MeasureTheory Finset Polynomial Polynomial.Chebyshev

noncomputable section

abbrev unitInterval := Icc (0 : ℝ) 1

theorem shiftedNode_mem (t : ℝ) : shiftedNode t ∈ unitInterval := by
  exact ⟨by unfold shiftedNode; linarith [Real.cos_le_one t],
    by unfold shiftedNode; linarith [Real.neg_one_le_cos t]⟩

theorem continuous_shiftedNode : Continuous shiftedNode :=
  (continuous_const.sub Real.continuous_cos).div_const _

theorem shiftedNode_hasDerivAt (t : ℝ) : HasDerivAt shiftedNode (Real.sin t/2) t := by
  unfold shiftedNode
  convert ((Real.hasDerivAt_cos t).const_sub 1).div_const 2 using 1
  ring

section Coefficient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def cosineCoeff (f : ℝ → E) (j : ℕ) : E :=
  ∫ t in (0 : ℝ)..Real.pi, Real.cos ((j : ℝ)*t) • f (shiftedNode t)

omit [CompleteSpace E] in
private theorem cosineIntegrable {f : ℝ → E} (hf : ContinuousOn f unitInterval) (j : ℕ) :
    IntervalIntegrable (fun t => Real.cos ((j : ℝ)*t) • f (shiftedNode t)) volume 0 Real.pi := by
  apply ContinuousOn.intervalIntegrable
  exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.smul
    (hf.comp continuous_shiftedNode.continuousOn (fun t _ => shiftedNode_mem t))

omit [CompleteSpace E] in
theorem norm_cosineCoeff_le {f : ℝ → E} {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ x ∈ unitInterval, ‖f x‖ ≤ B) (j : ℕ) :
    ‖cosineCoeff f j‖ ≤ Real.pi * B := by
  unfold cosineCoeff
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := Real.pi) (C := B)
    (f := fun t => Real.cos ((j : ℝ)*t) • f (shiftedNode t)) (fun t _ => by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ 1 * B := mul_le_mul (Real.abs_cos_le_one _) (h _ (shiftedNode_mem _)) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _)
  simpa [abs_of_pos Real.pi_pos, mul_comm] using hh

/-- The exact coefficient recurrence in v13 Appendix A, valid for vector-valued f. -/
theorem cosineCoeff_recurrence {f df : ℝ → E} {j : ℕ} (hj : 0 < j)
    (hf : ContinuousOn f unitInterval) (hdf : ContinuousOn df unitInterval)
    (hd : ∀ x ∈ unitInterval, HasDerivAt f (df x) x) :
    (4 * (j : ℝ)) • cosineCoeff f j = cosineCoeff df (j+1) - cosineCoeff df (j-1) := by
  let W : ℝ → E := fun t => (4 * Real.sin ((j : ℝ)*t)) • f (shiftedNode t)
  let a : ℝ → E := fun t => Real.cos ((j : ℝ)*t) • f (shiftedNode t)
  let b : ℝ → E := fun t => Real.cos ((j+1 : ℕ) * t) • df (shiftedNode t)
  let c : ℝ → E := fun t => Real.cos ((j-1 : ℕ) * t) • df (shiftedNode t)
  have hW (t : ℝ) : HasDerivAt W ((4*(j : ℝ)) • a t + (c t - b t)) t := by
    have hs := ((Real.hasDerivAt_sin ((j : ℝ)*t)).comp t ((hasDerivAt_id t).const_mul (j : ℝ))).const_mul 4
    have hdf' := (hd (shiftedNode t) (shiftedNode_mem t)).scomp t (shiftedNode_hasDerivAt t)
    have h := hs.smul hdf'
    convert h using 1
    · rfl
    · dsimp [a, b, c]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.succ_le_of_lt hj)]
      norm_num only [Nat.cast_one]
      rw [add_mul, sub_mul, one_mul, Real.cos_sub, Real.cos_add]
      module
  have hint : IntervalIntegrable (fun t => (4*(j : ℝ)) • a t + (c t - b t)) volume 0 Real.pi :=
    ((cosineIntegrable hf j).smul _).add ((cosineIntegrable hdf (j-1)).sub (cosineIntegrable hdf (j+1)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hW t) hint
  have hz : W Real.pi - W 0 = 0 := by
    simp [W, Real.sin_nat_mul_pi]
  have ia : IntervalIntegrable (fun t => (4*(j : ℝ)) • a t) volume 0 Real.pi :=
    (cosineIntegrable hf j).smul _
  have ib : IntervalIntegrable b volume 0 Real.pi := cosineIntegrable hdf (j+1)
  have ic : IntervalIntegrable c volume 0 Real.pi := cosineIntegrable hdf (j-1)
  rw [hz, intervalIntegral.integral_add ia (ic.sub ib),
    intervalIntegral.integral_sub ic ib, intervalIntegral.integral_smul] at he
  change (4*(j : ℝ)) • cosineCoeff f j + (cosineCoeff df (j-1) - cosineCoeff df (j+1)) = 0 at he
  apply eq_of_sub_eq_zero
  convert he using 1
  abel

/-- Iterate the exact coefficient recurrence with a protected positive
frequency margin a. Each application costs at most 1/(2a). -/
theorem cosineCoeff_decay_margin (L : ℕ) (f : ℕ → ℝ → E)
    (hCont : ∀ k ≤ L, ContinuousOn (f k) unitInterval)
    (hDer : ∀ k < L, ∀ x ∈ unitInterval, HasDerivAt (f k) (f (k+1) x) x)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ x ∈ unitInterval, ‖f L x‖ ≤ B)
    (j : ℕ) {a : ℝ} (ha : 0 < a) (hgap : a + (L : ℝ) ≤ j) :
    ‖cosineCoeff (f 0) j‖ ≤ Real.pi * B / (2*a)^L := by
  induction L generalizing f j with
  | zero => simpa using norm_cosineCoeff_le hB hTop j
  | succ L ih =>
    have hjr : (0 : ℝ) < j := by
      have h := Nat.cast_nonneg (α := ℝ) L
      rw [Nat.cast_succ] at hgap
      linarith
    have hj : 0 < j := by exact_mod_cast hjr
    have hCont' : ∀ k ≤ L, ContinuousOn (f (k+1)) unitInterval :=
      fun k hk => hCont (k+1) (Nat.succ_le_succ hk)
    have hDer' : ∀ k < L, ∀ x ∈ unitInterval, HasDerivAt (f (k+1)) (f (k+1+1) x) x :=
      fun k hk => hDer (k+1) (Nat.succ_lt_succ hk)
    have hminus : a + (L : ℝ) ≤ ((j-1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hj), Nat.cast_one]
      rw [Nat.cast_succ] at hgap
      linarith
    have hplus : a + (L : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      rw [Nat.cast_succ] at hgap
      linarith
    have hb := ih (fun k => f (k+1)) hCont' hDer' hTop (j+1) hplus
    have hc := ih (fun k => f (k+1)) hCont' hDer' hTop (j-1) hminus
    have he := cosineCoeff_recurrence (j := j) hj
      (hCont 0 (Nat.zero_le _)) (hCont 1 (by omega)) (hDer 0 (Nat.succ_pos L))
    let R := Real.pi * B
    let Z := (2*a)^L
    have hZ : 0 < Z := pow_pos (by linarith) _
    have hA : (4*(j : ℝ)) * ‖cosineCoeff (f 0) j‖ ≤ R/Z + R/Z := by
      have h := norm_sub_le (cosineCoeff (f 1) (j+1)) (cosineCoeff (f 1) (j-1))
      rw [← he, norm_smul, Real.norm_of_nonneg (by positivity)] at h
      exact h.trans (add_le_add hb hc)
    have haj : a ≤ j := by linarith [Nat.cast_nonneg (α := ℝ) (L+1)]
    have hA' := (mul_le_mul_of_nonneg_right (by linarith : 4*a ≤ 4*(j : ℝ))
      (norm_nonneg (cosineCoeff (f 0) j))).trans hA
    apply (le_div_iff₀ (pow_pos (by linarith : 0 < 2*a) _)).2
    calc
      _ = ((4*a)*‖cosineCoeff (f 0) j‖) * (Z/2) := by
        dsimp [Z]
        rw [pow_succ]
        ring
      _ ≤ (R/Z + R/Z) * (Z/2) := mul_le_mul_of_nonneg_right hA' (by positivity)
      _ = R := by field_simp [hZ.ne']; ring

/-- If the frequency is at least 2L, the protected frequency can be j/2.
This gives the exact j^{-L} coefficient decay in Appendix A. -/
theorem cosineCoeff_decay (L : ℕ) (f : ℕ → ℝ → E)
    (hCont : ∀ k ≤ L, ContinuousOn (f k) unitInterval)
    (hDer : ∀ k < L, ∀ x ∈ unitInterval, HasDerivAt (f k) (f (k+1) x) x)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ x ∈ unitInterval, ‖f L x‖ ≤ B)
    {j : ℕ} (hj : 0 < j) (hgap : 2*L ≤ j) :
    ‖cosineCoeff (f 0) j‖ ≤ Real.pi*B / (j : ℝ)^L := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hgapr : (2 : ℝ)*L ≤ j := by exact_mod_cast hgap
  have h := cosineCoeff_decay_margin L f hCont hDer hB hTop j (a := (j : ℝ)/2)
    (by positivity) (by linarith)
  rwa [show 2*((j : ℝ)/2) = j by ring] at h

end Coefficient

/-- The manuscript's shifted Chebyshev basis on [0,1]. -/
def mode (j : ℕ) (x : ℝ) : ℝ := (T ℝ (j : ℤ)).eval (1-2*x)

def modeSlope (j : ℕ) (x : ℝ) : ℝ :=
  -2 * (derivative (T ℝ (j : ℤ))).eval (1-2*x)

theorem mode_hasDerivAt (j : ℕ) (x : ℝ) : HasDerivAt (mode j) (modeSlope j x) x := by
  have hi : HasDerivAt (fun z : ℝ => 1-2*z) (-2) x := by
    convert ((hasDerivAt_id x).const_mul 2).const_sub 1 using 1
    all_goals norm_num
  have ho := (T ℝ (j : ℤ)).hasDerivAt (1-2*x)
  convert ho.comp x hi using 1
  · rfl
  · exact mul_comm _ _

private theorem abs_eval_T_le (j : ℤ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    |(T ℝ j).eval y| ≤ 1 := by
  rw [← Real.cos_arccos hy.1 hy.2, T_real_cos]
  exact Real.abs_cos_le_one _

private theorem abs_eval_T_derivative_le (j : ℕ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    |(derivative (T ℝ (j : ℤ))).eval y| ≤ (j : ℝ)^2 := by
  -- Use the nonnegative Chebyshev-span expansion from Mathlib; do not
  -- import the entire RootsExtrema module and its unrelated arithmetic dependencies.
  let S : Submodule ℕ ℝ[X] :=
    { carrier := {P | |P.eval y| ≤ P.eval 1}
      zero_mem' := by simp
      add_mem' := by
        intro p q hp hq
        change |(p+q).eval y| ≤ (p+q).eval 1
        change |p.eval y| ≤ p.eval 1 at hp
        change |q.eval y| ≤ q.eval 1 at hq
        simp only [eval_add]
        exact (abs_add_le _ _).trans (add_le_add hp hq)
      smul_mem' := by
        intro n p hp
        change |(n • p).eval y| ≤ (n • p).eval 1
        change |p.eval y| ≤ p.eval 1 at hp
        simp only [nsmul_eq_mul, eval_natCast_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n) }
  have hS : Submodule.span ℕ ((fun m : ℕ => T ℝ m) '' Set.Ico 0 j) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro P ⟨k, _, rfl⟩
    change |(T ℝ (k : ℤ)).eval y| ≤ (T ℝ (k : ℤ)).eval 1
    simpa using abs_eval_T_le (k : ℤ) hy
  have h := hS (T_derivative_mem_span_T (R := ℝ) j)
  change |(derivative (T ℝ (j : ℤ))).eval y| ≤ (derivative (T ℝ (j : ℤ))).eval 1 at h
  simpa only [derivative_T_eval_one, Int.cast_natCast] using h

theorem abs_mode_le_one (j : ℕ) {x : ℝ} (hx : x ∈ unitInterval) : |mode j x| ≤ 1 := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := hx
  exact abs_eval_T_le _ ⟨by linarith [hx'.2], by linarith [hx'.1]⟩

theorem abs_modeSlope_le (j : ℕ) {x : ℝ} (hx : x ∈ unitInterval) :
    |modeSlope j x| ≤ 2*(j : ℝ)^2 := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := hx
  unfold modeSlope
  rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left (abs_eval_T_derivative_le j
    ⟨by linarith [hx'.2], by linarith [hx'.1]⟩) (by norm_num)

private theorem reciprocal_step (k : ℕ) {x : ℝ} (hx : 1 < x) :
    1/x^(k+2) ≤ 1/(x-1)^(k+1) - 1/x^(k+1) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x-1 := by linarith
  have hprod : 0 < (x-1)*x^k := mul_pos hy0 (pow_pos hx0 _)
  have hle : (x-1)^(k+1) ≤ (x-1)*x^k := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0.le (by linarith) k) hy0.le).trans_eq
      (mul_comm _ _)
  calc
    _ ≤ 1/((x-1)*x^(k+1)) := by
      rw [pow_succ x (k+1)]
      refine one_div_le_one_div_of_le (mul_pos hy0 (pow_pos hx0 _)) ?_
      calc
        _ ≤ x * x^(k+1) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0.le _)
        _ = _ := mul_comm _ _
    _ = 1/((x-1)*x^k) - 1/x^(k+1) := by
      rw [pow_succ]
      field_simp [hx0.ne', hy0.ne']; ring
    _ ≤ _ := sub_le_sub_right (one_div_le_one_div_of_le (pow_pos hy0 _) hle) _

/-- An elementary integral-test rate via positive telescoping bounds.
No analytic convergence property of the original force series is used. -/
theorem reciprocal_tail_sum_le {M : ℕ} (hM : 2 ≤ M) (N k : ℕ) :
    (∑ i ∈ range N, 1/((M+i : ℕ) : ℝ)^(k+2)) ≤ 1/((M-1 : ℕ) : ℝ)^(k+1) := by
  let f : ℕ → ℝ := fun i => 1/((M-1+i : ℕ) : ℝ)^(k+1)
  calc
    _ ≤ ∑ i ∈ range N, (f i - f (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      have h' : 1 < ((M+i : ℕ) : ℝ) := by exact_mod_cast (show 1 < M+i by omega)
      have hd : M - 1 + (i+1) = M+i := by omega
      have he : M-1+i = M+i-1 := by omega
      simp only [f, hd, he, Nat.cast_sub (show 1 ≤ M+i by omega), Nat.cast_one]
      exact reciprocal_step k h'
    _ = f 0 - f N := sum_range_sub' f N
    _ ≤ _ := by
      have hfN : 0 ≤ f N := by dsimp [f]; positivity
      simpa only [f, Nat.add_zero] using (sub_le_self (f 0) hfN)

section Tail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] in
/-- Absolute summability and the quantitative tail bound under a
pointwise inverse-power majorant. -/
theorem absolute_tail_of_majorant {M k : ℕ} (hM : 2 ≤ M) (u : ℕ → E)
    {A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ j, M ≤ j → ‖u j‖ ≤ A*(1/(j : ℝ)^(k+2))) :
    Summable (fun i => ‖u (M+i)‖) ∧ Summable (fun i => u (M+i)) ∧
      ‖∑' i, u (M+i)‖ ≤ A / ((M-1 : ℕ) : ℝ)^(k+1) := by
  have hN (N : ℕ) : (∑ i ∈ range N, ‖u (M+i)‖) ≤ A / ((M-1 : ℕ) : ℝ)^(k+1) := by
    calc
      _ ≤ ∑ i ∈ range N, A*(1/((M+i : ℕ) : ℝ)^(k+2)) :=
        sum_le_sum (fun i _ => hu (M+i) (by omega))
      _ = A * (∑ i ∈ range N, 1/((M+i : ℕ) : ℝ)^(k+2)) := (mul_sum _ _ _).symm
      _ ≤ _ := by
        simpa only [mul_one_div] using
          mul_le_mul_of_nonneg_left (reciprocal_tail_sum_le hM N k) hA
  have hs := summable_of_sum_range_le (fun i => norm_nonneg (u (M+i))) hN
  exact ⟨hs, hs.of_norm, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_range_le hN)⟩

/-- Value and slope tail rates for arbitrary coefficients satisfying
the j^{-(k+4)} certificate. The slope loses exactly two powers before
summation, giving the Appendix A exponent 3-L for L=k+4. -/
theorem chebyshev_tail_of_certificate {M k : ℕ} (hM : 2 ≤ M) (a : ℕ → E)
    {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ j, M ≤ j → ‖a j‖ ≤ C/(j : ℝ)^(k+4))
    {x : ℝ} (hx : x ∈ unitInterval) :
    (Summable (fun i => ‖mode (M+i) x • a (M+i)‖) ∧
      Summable (fun i => mode (M+i) x • a (M+i)) ∧
      ‖∑' i, mode (M+i) x • a (M+i)‖ ≤ C / ((M-1 : ℕ) : ℝ)^(k+1)) ∧
    (Summable (fun i => ‖modeSlope (M+i) x • a (M+i)‖) ∧
      Summable (fun i => modeSlope (M+i) x • a (M+i)) ∧
      ‖∑' i, modeSlope (M+i) x • a (M+i)‖ ≤ (2*C) / ((M-1 : ℕ) : ℝ)^(k+1)) := by
  constructor
  · apply absolute_tail_of_majorant (k := k) hM (fun j => mode j x • a j) hC
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hj0 : (0 : ℝ) < j := by linarith
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ 1*(C/(j : ℝ)^(k+4)) :=
        mul_le_mul (abs_mode_le_one j hx) (ha j hj) (norm_nonneg _) zero_le_one
      _ = C/(j : ℝ)^(k+4) := one_mul _
      _ ≤ C * (1/(j : ℝ)^(k+2)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hC (pow_pos hj0 _)
          (pow_le_pow_right₀ hj1 (by omega))
  · apply absolute_tail_of_majorant (k := k) hM (fun j => modeSlope j x • a j) (by positivity : 0 ≤ 2*C)
    intro j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (2*(j : ℝ)^2) * (C/(j : ℝ)^(k+4)) :=
        mul_le_mul (abs_modeSlope_le j hx) (ha j hj) (norm_nonneg _) (by positivity)
      _ = (2*C) * (1/(j : ℝ)^(k+2)) := by
        rw [show k+4 = (k+2)+2 by omega, pow_add]
        field_simp [hj0.ne']

/-- The conventional Chebyshev coefficient of positive degree,
twice the angular cosine coefficient divided by π. -/
def positiveModeCoefficient (f : ℝ → E) (j : ℕ) : E :=
  (2/Real.pi) • cosineCoeff f j

theorem positiveModeCoefficient_bound (L : ℕ) (f : ℕ → ℝ → E)
    (hCont : ∀ k ≤ L, ContinuousOn (f k) unitInterval)
    (hDer : ∀ k < L, ∀ x ∈ unitInterval, HasDerivAt (f k) (f (k+1) x) x)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ x ∈ unitInterval, ‖f L x‖ ≤ B)
    {j : ℕ} (hj : 0 < j) (hgap : 2*L ≤ j) :
    ‖positiveModeCoefficient (f 0) j‖ ≤ 2*B/(j : ℝ)^L := by
  have h := cosineCoeff_decay L f hCont hDer hB hTop hj hgap
  unfold positiveModeCoefficient
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2/Real.pi) * (Real.pi*B/(j : ℝ)^L) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      field_simp [Real.pi_ne_zero, hj0.ne']

/-- With L=k+4 and the Appendix A derivative-chain certificate, the value
and differentiated-mode tails are absolutely summable and have the
M^{3-L} rate (written using M-1 in the exact finite-constant bound). -/
theorem chebyshev_tail_from_derivatives {M k : ℕ} (hM : 2 ≤ M)
    (hFreq : 2*(k+4) ≤ M) (f : ℕ → ℝ → E)
    (hCont : ∀ q ≤ k+4, ContinuousOn (f q) unitInterval)
    (hDer : ∀ q < k+4, ∀ x ∈ unitInterval, HasDerivAt (f q) (f (q+1) x) x)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ x ∈ unitInterval, ‖f (k+4) x‖ ≤ B)
    {x : ℝ} (hx : x ∈ unitInterval) :
    (Summable (fun i => ‖mode (M+i) x • positiveModeCoefficient (f 0) (M+i)‖) ∧
      Summable (fun i => mode (M+i) x • positiveModeCoefficient (f 0) (M+i)) ∧
      ‖∑' i, mode (M+i) x • positiveModeCoefficient (f 0) (M+i)‖ ≤
        (2*B) / ((M-1 : ℕ) : ℝ)^(k+1)) ∧
    (Summable (fun i => ‖modeSlope (M+i) x • positiveModeCoefficient (f 0) (M+i)‖) ∧
      Summable (fun i => modeSlope (M+i) x • positiveModeCoefficient (f 0) (M+i)) ∧
      ‖∑' i, modeSlope (M+i) x • positiveModeCoefficient (f 0) (M+i)‖ ≤
        (2*(2*B)) / ((M-1 : ℕ) : ℝ)^(k+1)) :=
  chebyshev_tail_of_certificate hM _ (by positivity : 0 ≤ 2*B)
    (fun j hj => positiveModeCoefficient_bound _ f hCont hDer hB hTop
      (by omega : 0 < j) (hFreq.trans hj)) hx

/-- The degree-zero coefficient has the usual half normalization. -/
def modeCoefficient (f : ℝ → E) (j : ℕ) : E :=
  if j = 0 then (1/Real.pi) • cosineCoeff f 0 else positiveModeCoefficient f j

/-- Given the evaluation/reconstruction certificate for the cosine
series, the truncation error is bounded by the positive-degree tail. -/
theorem approximation_remainder_from_reconstruction {M k : ℕ} (hM : 2 ≤ M)
    (hFreq : 2*(k+4) ≤ M) (f : ℕ → ℝ → E)
    (hCont : ∀ q ≤ k+4, ContinuousOn (f q) unitInterval)
    (hDer : ∀ q < k+4, ∀ x ∈ unitInterval, HasDerivAt (f q) (f (q+1) x) x)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ x ∈ unitInterval, ‖f (k+4) x‖ ≤ B)
    {x : ℝ} (hx : x ∈ unitInterval)
    (hReconstruct : HasSum (fun j => mode j x • modeCoefficient (f 0) j) (f 0 x)) :
    ‖f 0 x - (∑ j ∈ range M, mode j x • modeCoefficient (f 0) j)‖ ≤
      (2*B) / ((M-1 : ℕ) : ℝ)^(k+1) := by
  have hs := hReconstruct.summable.sum_add_tsum_nat_add M
  rw [hReconstruct.tsum_eq] at hs
  have hCoeff (i : ℕ) : modeCoefficient (f 0) (i+M) = positiveModeCoefficient (f 0) (M+i) := by
    rw [modeCoefficient, ite_eq_right (show i+M ≠ 0 by omega), Nat.add_comm]
  have hMode (i : ℕ) : mode (i+M) x = mode (M+i) x := by rw [Nat.add_comm]
  simp_rw [hCoeff, hMode] at hs
  have he : f 0 x - (∑ j ∈ range M, mode j x • modeCoefficient (f 0) j) =
      ∑' i, mode (M+i) x • positiveModeCoefficient (f 0) (M+i) := by
    rw [← hs]
    abel
  rw [he]
  exact (chebyshev_tail_from_derivatives hM hFreq f hCont hDer hB hTop hx).1.2.2

omit [CompleteSpace E] in
/-- There is no derivative assumption on a finite Chebyshev
readout: termwise differentiation is exact. -/
theorem partialModes_hasDerivAt (M : ℕ) (u : ℕ → E) (x : ℝ) :
    HasDerivAt (fun y => ∑ j ∈ range M, mode j y • u j)
      (∑ j ∈ range M, modeSlope j x • u j) x :=
  HasDerivAt.fun_sum fun j _ => (mode_hasDerivAt j x).smul_const (u j)

/-- If the derivative is reconstructed by the differentiated series,
the derivative of the finite approximation has the same exponent. -/
theorem slope_remainder_from_reconstruction {M k : ℕ} (hM : 2 ≤ M)
    (hFreq : 2*(k+4) ≤ M) (f : ℕ → ℝ → E)
    (hCont : ∀ q ≤ k+4, ContinuousOn (f q) unitInterval)
    (hDer : ∀ q < k+4, ∀ x ∈ unitInterval, HasDerivAt (f q) (f (q+1) x) x)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ x ∈ unitInterval, ‖f (k+4) x‖ ≤ B)
    {x : ℝ} (hx : x ∈ unitInterval)
    (hReconstruct : HasSum (fun j => modeSlope j x • modeCoefficient (f 0) j) (f 1 x)) :
    ‖f 1 x - (∑ j ∈ range M, modeSlope j x • modeCoefficient (f 0) j)‖ ≤
      (2*(2*B)) / ((M-1 : ℕ) : ℝ)^(k+1) := by
  have hs := hReconstruct.summable.sum_add_tsum_nat_add M
  rw [hReconstruct.tsum_eq] at hs
  have hCoeff (i : ℕ) : modeCoefficient (f 0) (i+M) = positiveModeCoefficient (f 0) (M+i) := by
    rw [modeCoefficient, ite_eq_right (show i+M ≠ 0 by omega), Nat.add_comm]
  have hMode (i : ℕ) : modeSlope (i+M) x = modeSlope (M+i) x := by rw [Nat.add_comm]
  simp_rw [hCoeff, hMode] at hs
  have he : f 1 x - (∑ j ∈ range M, modeSlope j x • modeCoefficient (f 0) j) =
      ∑' i, modeSlope (M+i) x • positiveModeCoefficient (f 0) (M+i) := by
    rw [← hs]
    abel
  rw [he]
  exact (chebyshev_tail_from_derivatives hM hFreq f hCont hDer hB hTop hx).2.2.2

end Tail

end

end ColdStartV13.QuadratureTail
