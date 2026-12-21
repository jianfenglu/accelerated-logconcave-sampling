import ColdStartV13.SourceGaussianTails

/-! The normalized retained-fibre moment estimate underlying the polynomial
derivative-ratio claim in v13, §6.2, "Regularity and tail bounds". -/
namespace ColdStartV13.VisitGaussianProjectionMoments

open MeasureTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A two-sided joint Gaussian envelope controls the tail of a retained
conditional fibre without imposing a pointwise Gaussian fibre bound. -/
theorem retained_polynomial_moment
    (μ : Measure E) (k : ℕ) {C L c b : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hc : 0 < c) (hb : 0 ≤ b)
    (hi : Integrable (fun y : E => Real.exp (-(c/4)*‖y‖^2)) μ) :
    ∃ K > 0, ∀ (x : ℝ) (p f : E → ℝ), 0 ≤ x →
      Integrable p μ → (∀ y, 0 ≤ p y) →
      (∀ y, p y ≤ C * Real.exp (-c * ‖y‖^2)) →
      (L * Real.exp (-b * x^2) ≤ ∫ y, p y ∂μ) →
      AEStronglyMeasurable f μ → (∀ y, 0 ≤ f y) →
      (∀ y, f y ≤ (1+x+‖y‖)^k) →
      Integrable (fun y => f y * p y) μ ∧
        (∫ y, f y * p y ∂μ) / (∫ y, p y ∂μ) ≤ K*(1+x)^k := by
  obtain ⟨B,hB,habs⟩ :=
    SourceGaussianTails.polynomial_absorbed_in_gaussian (show 0 < c/2 by positivity) k
  let R := 1 + 4*b/c
  let g := fun y : E => Real.exp (-(c/4)*‖y‖^2)
  let A := ∫ y, g y ∂μ
  have hA : 0 ≤ A := integral_nonneg fun y => Real.exp_nonneg _
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨(1+R)^k+(C*B)*A/L, by positivity, ?_⟩
  intro x p f hx hp hn ht hl hf hfn hfp
  have hRc : b ≤ (c/2)*R^2 := by
    have h₁ : 2*b ≤ (c/2)*R := by
      dsimp [R]
      have hc' : c ≠ 0 := hc.ne'
      have he : c * (4*b/c) = 4*b := by field_simp
      nlinarith only [he,hc]
    have h₂ : R ≤ R^2 := by nlinarith only [hR,sq_nonneg (R-1)]
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ c/2 by positivity),hb]
  let Q := ((1+R)*(1+x))^k
  let U := (C*B)*(1+x)^k*Real.exp (-b*x^2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hdom (y : E) : f y*p y ≤ Q*p y + U*g y := by
    by_cases hy : ‖y‖ ≤ R*(1+x)
    · have hq : 1+x+‖y‖ ≤ (1+R)*(1+x) := by nlinarith only [hy]
      have hh := mul_le_mul_of_nonneg_right ((hfp y).trans
        (pow_le_pow_left₀ (by positivity) hq k)) (hn y)
      exact hh.trans (le_add_of_nonneg_right (mul_nonneg hU (Real.exp_nonneg _)))
    · have hxy : R*x ≤ ‖y‖ := by
        have hy' := le_of_lt (lt_of_not_ge hy)
        have hr0 : 0 ≤ R := by linarith
        linarith only [hy',hr0]
      have hxy2 := pow_le_pow_left₀ (by positivity : 0 ≤ R*x) hxy 2
      have hTail : b*x^2 ≤ (c/2)*‖y‖^2 := by
        have h₁ := mul_le_mul_of_nonneg_right hRc (sq_nonneg x)
        have h₂ := mul_le_mul_of_nonneg_left hxy2 (show 0 ≤ c/2 by positivity)
        nlinarith only [h₁,h₂]
      have hpoly : (1+x+‖y‖)^k ≤ (1+x)^k*(1+‖y‖)^k := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        nlinarith only [mul_nonneg hx (norm_nonneg y)]
      have hExp : Real.exp (-(c/2)*‖y‖^2) ≤ Real.exp (-b*x^2) :=
        Real.exp_le_exp.mpr (by linarith only [hTail])
      have hAbs := habs ‖y‖ (norm_nonneg y)
      have hquarter : c/2/2 = c/4 := by ring
      rw [hquarter] at hAbs
      calc
        f y*p y ≤ ((1+x)^k*(1+‖y‖)^k)*(C*Real.exp (-c*‖y‖^2)) :=
          mul_le_mul ((hfp y).trans hpoly) (ht y) (hn y) (by positivity)
        _ = C*(1+x)^k*((1+‖y‖)^k*Real.exp (-(c/2)*‖y‖^2))*
              Real.exp (-(c/2)*‖y‖^2) := by
          rw [show -c*‖y‖^2 = -(c/2)*‖y‖^2 + -(c/2)*‖y‖^2 by ring,
            Real.exp_add]
          ring
        _ ≤ C*(1+x)^k*(B*g y)*Real.exp (-b*x^2) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hAbs (by positivity)) hExp
            (Real.exp_nonneg _) (by dsimp [g]; positivity)
        _ = U*g y := by dsimp [U]; ring
        _ ≤ Q*p y + U*g y := le_add_of_nonneg_left (mul_nonneg hQ (hn y))
  have hIntDom := (hp.const_mul Q).add (hi.const_mul U)
  have hInt : Integrable (fun y => f y*p y) μ := hIntDom.mono'
    (hf.mul hp.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (hfn y) (hn y))]
      exact hdom y)
  have hI := integral_mono hInt hIntDom hdom
  change (∫ y, f y*p y ∂μ) ≤ ∫ y, Q*p y+U*g y ∂μ at hI
  rw [integral_add (hp.const_mul Q) (hi.const_mul U),integral_const_mul,integral_const_mul] at hI
  let m := ∫ y, p y ∂μ
  have hm : 0 < m := lt_of_lt_of_le (by positivity : 0 < L*Real.exp (-b*x^2)) hl
  have hU' : U*A ≤ ((C*B)*(1+x)^k*A/L)*m := by
    calc
      U*A = (((C*B)*(1+x)^k*A/L)*(L*Real.exp (-b*x^2))) := by
        dsimp [U]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  refine ⟨hInt, (div_le_iff₀ hm).2 ?_⟩
  calc
    (∫ y, f y * p y ∂μ) ≤ Q*m + U*A := hI
    _ ≤ Q*m + ((C*B)*(1+x)^k*A/L)*m := add_le_add_right hU' _
    _ = (((1+R)^k+(C*B)*A/L)*(1+x)^k)*m := by
      dsimp [Q]
      rw [mul_pow]
      ring

/-- The joint lower envelope supplies the required marginal lower bound.
Both the Gaussian exponent and normalizing constant are uniform in the
retained coordinate. -/
theorem marginal_lower_of_joint
    {H : Type*} [NormedAddCommGroup H] (μ : Measure E)
    (p : H × E → ℝ) {L b : ℝ} (hL : 0 < L) (hb : 0 ≤ b)
    (hp : ∀ x, Integrable (fun y => p (x,y)) μ)
    (hlo : ∀ xy, L*Real.exp (-b*‖xy‖^2) ≤ p xy)
    (hi : Integrable (fun y : E => Real.exp (-b*‖y‖^2)) μ)
    (hI : 0 < ∫ y : E, Real.exp (-b*‖y‖^2) ∂μ) :
    ∃ L' > 0, ∀ x, L'*Real.exp (-b*‖x‖^2) ≤ ∫ y, p (x,y) ∂μ := by
  refine ⟨L*(∫ y : E, Real.exp (-b*‖y‖^2) ∂μ), mul_pos hL hI, ?_⟩
  intro x
  have hh (y : E) : ‖(x,y)‖^2 ≤ ‖x‖^2+‖y‖^2 := by
    change max ‖x‖ ‖y‖ ^ 2 ≤ ‖x‖^2+‖y‖^2
    rcases le_total ‖x‖ ‖y‖ with h | h
    · rw [max_eq_right h]
      nlinarith only [sq_nonneg ‖x‖]
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg ‖y‖]
  have hCmp (y : E) :
      (L*Real.exp (-b*‖x‖^2))*Real.exp (-b*‖y‖^2) ≤ p (x,y) := by
    refine le_trans ?_ (hlo (x,y))
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (hh y) hb]
  have h := integral_mono (hi.const_mul (L*Real.exp (-b*‖x‖^2))) (hp x) hCmp
  rw [integral_const_mul] at h
  convert h using 1
  ring

#print axioms retained_polynomial_moment
#print axioms marginal_lower_of_joint
end
end ColdStartV13.VisitGaussianProjectionMoments
