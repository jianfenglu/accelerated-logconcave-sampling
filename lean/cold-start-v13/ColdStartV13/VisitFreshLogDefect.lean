import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fresh-input §6.2: a direct estimate on a normalized logarithmic density
ratio from its difference of expectations. This avoids a separate
application of Pinsker while preserving arbitrary-order smallness. -/
namespace ColdStartV13.VisitFreshLogDefect
open MeasureTheory Real
open scoped ENNReal
noncomputable section

theorem weighted_log_defect (t : ℝ) {s : ℝ} (hs : 0 < s) :
    s * |t| ≤ s^2 + (1+s) * (t * (1-exp (-t))) := by
  have hp := exp_pos (-t)
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have he : exp (-t) ≤ 1 := by simpa using exp_le_exp.mpr (neg_nonpos.mpr ht)
    have hl := mul_le_mul_of_nonneg_right (add_one_le_exp t) hp.le
    rw [← exp_add] at hl
    simp only [add_neg_cancel, exp_zero] at hl
    by_cases h : t ≤ s
    · have hc := mul_nonneg (by linarith : 0 ≤ 1+s) (mul_nonneg ht (sub_nonneg.mpr he))
      nlinarith only [mul_le_mul_of_nonneg_left h hs.le,hc]
    · have hst := mul_le_mul_of_nonneg_right (le_of_not_ge h) hp.le
      have hj : s ≤ (1+s)*(1-exp (-t)) := by nlinarith only [hl,hst]
      nlinarith only [mul_le_mul_of_nonneg_right hj ht,sq_nonneg s]
  · rw [abs_of_neg ht]
    have he := add_one_le_exp (-t)
    have hd := mul_le_mul_of_nonneg_left he (neg_nonneg.mpr ht.le)
    have he' : 0 ≤ t*(1-exp (-t)) := mul_nonneg_of_nonpos_of_nonpos ht.le (by linarith)
    have hh := mul_nonneg hs.le he'
    nlinarith only [hd,hh,sq_nonneg (s+t),sq_nonneg s,sq_nonneg t]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The expectation of the second term is exactly the expectation under the
pullback probability with density exp(-j). -/
theorem l1_from_expectation_difference
    (j : Ω → ℝ) (hj : Integrable j μ)
    (hw : Integrable (fun a => j a * exp (-(j a))) μ)
    {s : ℝ} (hs : 0 < s) :
    s * (∫ a, |j a| ∂μ) ≤ s^2 + (1+s) *
      ((∫ a, j a ∂μ) - ∫ a, j a * exp (-(j a)) ∂μ) := by
  have hg : Integrable (fun a => j a-j a*exp (-(j a))) μ := hj.sub hw
  have hn := (integrable_const (s^2 : ℝ)).add (hg.const_mul (1+s))
  have H := integral_mono (hj.abs.const_mul s) hn (fun a => by
    change s*|j a| ≤ s^2+(1+s)*(j a-j a*exp (-(j a)))
    simpa only [mul_sub, mul_one] using weighted_log_defect (j a) hs)
  change (∫ a, s*|j a| ∂μ) ≤ ∫ a, s^2 + (1+s)*(j a-j a*exp (-(j a))) ∂μ at H
  rw [integral_add (integrable_const (s^2 : ℝ)) (hg.const_mul (1+s))] at H
  simpa only [integral_const_mul,integral_const,probReal_univ,one_smul,integral_sub hj hw] using H

end
end ColdStartV13.VisitFreshLogDefect
