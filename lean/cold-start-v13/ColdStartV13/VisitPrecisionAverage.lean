import ColdStartV13.VisitLengthEnds

/-!
# Translated exponential precision average in (6.1)

The precision used solely in the analysis has the truncated density
proportional to exp(-p) on [10, 10+100L]. The longer-interval bound
states explicitly which shifted endpoints must be controlled.
-/

namespace ColdStartV13.VisitPrecisionAverage

open MeasureTheory Set Real

noncomputable section

def endPoint (L : ℝ) : ℝ := 10+100*L

def normalization (L : ℝ) : ℝ := ∫ p in (10:ℝ)..endPoint L, exp (-p)

def average (L : ℝ) (k : ℝ → ℝ) : ℝ :=
  (∫ p in (10:ℝ)..endPoint L, exp (-p)*k p)/normalization L

private theorem weight_integrable (k : ℝ → ℝ) (hk : Measurable k) {a b B : ℝ}
    (hab : a ≤ b) (h₀ : ∀ x, 0 ≤ k x) (hB : ∀ x, k x ≤ B) :
    IntervalIntegrable (fun x => exp (-x)*k x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound (by fun_prop) (exp (-a)*B) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (h₀ x))]
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hx.1.le)) (hB x)
    (h₀ x) (exp_pos _).le

theorem normalization_lower {L : ℝ} (hL : 1 ≤ L) : exp (-11) ≤ normalization L := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun p : ℝ => exp (-p)) volume a b :=
    (by fun_prop : Continuous (fun p : ℝ => exp (-p))).intervalIntegrable
  have h := intervalIntegral.integral_mono_on (by norm_num : (10:ℝ) ≤ 11)
    (intervalIntegrable_const (c:=exp (-11))) (hint 10 11)
    (fun p hp => Real.exp_le_exp.mpr (neg_le_neg hp.2))
  have h11 : (11:ℝ) ≤ endPoint L := by unfold endPoint; linarith
  have hh := intervalIntegral.integral_mono_interval (μ:=volume) (f:=fun p : ℝ => exp (-p))
    (c:=10) le_rfl (by norm_num : (10:ℝ) ≤ 11) h11
    (ae_of_all _ fun _ => (exp_pos _).le) (hint 10 _)
  rw [intervalIntegral.integral_const] at h
  simp only [show (11:ℝ)-10=1 by norm_num,smul_eq_mul,one_mul] at h
  exact h.trans hh

theorem normalization_pos {L : ℝ} (hL : 1 ≤ L) : 0 < normalization L :=
  (exp_pos _).trans_le (normalization_lower hL)

theorem precision_translate_bound (k : ℝ → ℝ) (hk : Measurable k) {B C L : ℝ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (h₀ : ∀ x, 0 ≤ k x) (hB : ∀ x, k x ≤ B) :
    average L (fun p => k (p+C)) ≤ exp C * average L k +
      exp C*C*exp (1-100*L)*B := by
  let M := endPoint L
  let w := fun p : ℝ => exp (-p)*k p
  have hM : 10 ≤ M := by unfold M endPoint; linarith
  have hMC : M ≤ M+C := by linarith
  have hint : ∀ a b : ℝ, a ≤ b → IntervalIntegrable w volume a b :=
    fun _ _ h => weight_integrable k hk h h₀ hB
  have hPos : ∀ r, 0 ≤ w r := fun r => mul_nonneg (exp_pos _).le (h₀ r)
  have hB₀ : 0 ≤ B := (h₀ 10).trans (hB 10)
  have hTranslate :
      (∫ p in (10:ℝ)..M, exp (-p)*k (p+C)) = exp C * ∫ r in 10+C..M+C, w r := by
    rw [← intervalIntegral.integral_comp_add_right w C,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    change exp (-r)*k (r+C) = exp C*(exp (-(r+C))*k (r+C))
    rw [← mul_assoc,← Real.exp_add,show C+-(r+C) = -r by ring]
  have hShift : (∫ r in 10+C..M+C, w r) ≤ (∫ r in (10:ℝ)..M, w r) +
      ∫ r in M..M+C, w r := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint 10 M hM) (hint M (M+C) hMC)]
    exact intervalIntegral.integral_mono_interval
      (show (10:ℝ) ≤ 10+C by linarith) (by linarith : 10+C ≤ M+C) le_rfl
      (ae_of_all _ hPos) (hint 10 (M+C) (hM.trans hMC))
  have hTail : (∫ r in M..M+C, w r) ≤ C*exp (-M)*B := by
    have h := intervalIntegral.integral_mono_on hMC (hint M (M+C) hMC)
      (intervalIntegrable_const (c:=exp (-M)*B))
      (fun r hr => mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hr.1)) (hB r)
        (h₀ r) (exp_pos _).le)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    convert h using 1
    ring
  have hN := normalization_pos hL
  change (∫ p in (10:ℝ)..M, exp (-p)*k (p+C))/normalization L ≤
    exp C*((∫ p in (10:ℝ)..M, w p)/normalization L)+exp C*C*exp (1-100*L)*B
  rw [hTranslate]
  calc
    _ ≤ exp C*((∫ p in (10:ℝ)..M, w p)+C*exp (-M)*B)/normalization L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hShift.trans (add_le_add le_rfl hTail)) (exp_pos _).le) hN.le
    _ = exp C*((∫ p in (10:ℝ)..M, w p)/normalization L) +
          exp C*C*(exp (-M)/normalization L)*B := by ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      have h : exp (-M)/normalization L ≤ exp (1-100*L) := by
        apply (div_le_iff₀ hN).mpr
        calc
          _ = exp (1-100*L)*exp (-11) := by
            rw [← Real.exp_add]
            congr 1
            unfold M endPoint
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (normalization_lower hL) (exp_pos _).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (mul_nonneg (exp_pos _).le hC)) hB₀

end
end ColdStartV13.VisitPrecisionAverage
