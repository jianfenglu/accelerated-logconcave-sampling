import ColdStartV13.VisitDerivativeWindowBudget

/-! Exact positive/negative precision selectors for the absolute hard
mixed term in Appendix B. There is no triangle-inequality reversal
or replacement by a single unsigned precision average. -/
namespace ColdStartV13.VisitPrecisionSignSelection
open MeasureTheory Filter Real Set
open scoped ENNReal
noncomputable section

def signPick (b : Bool) (F : ℝ → ℝ) (p : ℝ) : ℝ :=
  if b then (if 0 ≤ F p then 1 else 0) else (if F p < 0 then 1 else 0)

theorem signPick_measurable {F : ℝ → ℝ} (hF : Measurable F) (b : Bool) :
    Measurable (signPick b F) := by
  cases b
  · unfold signPick
    simpa only [Bool.false_eq_true,ite_false] using
      Measurable.ite (measurableSet_lt hF measurable_const) (measurable_const : Measurable fun _ : ℝ => (1:ℝ)) measurable_const
  · unfold signPick
    simpa only [ite_true] using
      Measurable.ite (measurableSet_le measurable_const hF) (measurable_const : Measurable fun _ : ℝ => (1:ℝ)) measurable_const

theorem signPick_nonnegative (b : Bool) (F : ℝ → ℝ) (p : ℝ) :
    0 ≤ signPick b F p ∧ signPick b F p ≤ 1 := by
  unfold signPick
  split <;> split <;> norm_num

theorem abs_eq_signPick (F : ℝ → ℝ) (p : ℝ) :
    |F p| = signPick true F p*F p - signPick false F p*F p := by
  by_cases h : 0 ≤ F p
  · simp [signPick,h,not_lt.mpr h,abs_of_nonneg h]
  · have hs := lt_of_not_ge h
    simp [signPick,h,hs,abs_of_neg hs]

theorem signed_window_bounds_abs (ρ : Measure ℝ) (F : ℝ → ℝ)
    (hMeas : Measurable F) (hF : Integrable F ρ) {A B : ℝ}
    (hpos : (∫ p, signPick true F p*F p ∂ρ) ≤ A)
    (hneg : -(∫ p, signPick false F p*F p ∂ρ) ≤ B) :
    (∫ p, |F p| ∂ρ) ≤ A+B := by
  have hI (b : Bool) : Integrable (fun p => signPick b F p*F p) ρ :=
    hF.abs.mono' ((signPick_measurable hMeas b).mul hMeas).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [norm_mul,Real.norm_of_nonneg (signPick_nonnegative b F p).1,
          Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (signPick_nonnegative b F p).2)
  simp_rw [abs_eq_signPick F]
  rw [integral_sub (hI true) (hI false),sub_eq_add_neg]
  exact add_le_add hpos hneg

end
end ColdStartV13.VisitPrecisionSignSelection

open ColdStartV13.VisitPrecisionSignSelection
#print axioms signPick_measurable
#print axioms signed_window_bounds_abs
