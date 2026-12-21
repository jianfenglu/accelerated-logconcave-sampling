import ColdStartV13.VisitPrecisionAverage
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Unit-block midpoint aggregation used after the one-observation lemma

The hypothesis is the unit-block one-observation estimate for each
retained-data upper precision in the complete shifted interval. This
file only aggregates it; it does not prove the mixed derivative estimate.
-/

namespace ColdStartV13.VisitMidpointAverage

open MeasureTheory Set Real VisitPrecisionAverage

noncomputable section

def weight (k : ℝ → ℝ) (x : ℝ) : ℝ := exp (-x)*k x

def geometric (F G : ℝ → ℝ) (x : ℝ) : ℝ := √(F x)*√(G x)

theorem weighted_block {a C : ℝ} {B H : ℝ → ℝ} (hC : 0 ≤ C)
    (hB : ∀ t, 0 ≤ B t) (hH : ∀ t, 0 ≤ H t)
    (hBi : IntervalIntegrable B volume a (a+1))
    (hBw : IntervalIntegrable (weight B) volume a (a+1))
    (hHw : IntervalIntegrable (weight H) volume (a+2) (a+3))
    (hLocal : ∀ v ∈ Icc (a+2) (a+3), (∫ p in a..a+1, B p) ≤ C*H v) :
    (∫ p in a..a+1, weight B p) ≤ exp 3*C*(∫ v in a+2..a+3, weight H v) := by
  let U := ∫ p in a..a+1, weight B p
  have hlo : U ≤ exp (-a)*(∫ p in a..a+1, B p) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) hBw (hBi.const_mul _)
    intro r hr
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hr.1)) (hB r)
  have hAt : ∀ v ∈ Icc (a+2) (a+3), U ≤ exp 3*C*weight H v := by
    intro v hv
    calc
      _ ≤ exp (-a)*(C*H v) := hlo.trans
        (mul_le_mul_of_nonneg_left (hLocal v hv) (exp_pos _).le)
      _ ≤ exp (3-v)*(C*H v) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hv.2]))
          (mul_nonneg hC (hH v))
      _ = _ := by unfold weight; rw [sub_eq_add_neg,Real.exp_add]; ring
  have hInt := intervalIntegral.integral_mono_on
    (by linarith : a+2 ≤ a+3) (intervalIntegrable_const (c:=U))
    (hHw.const_mul (exp 3*C)) hAt
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    show a+3-(a+2)=1 by ring,one_mul] at hInt
  exact hInt

private theorem slice_integrability {F : ℝ → ℝ} {a b u v : ℝ}
    (h : IntervalIntegrable F volume a b) (hab : a ≤ b) (huv : u ≤ v)
    (ha : a ≤ u) (hb : v ≤ b) : IntervalIntegrable F volume u v := by
  apply h.mono_set'
  rw [uIoc_of_le hab,uIoc_of_le huv]
  exact Ioc_subset_Ioc ha hb

theorem sum_weighted_blocks {a C : ℝ} (n : ℕ) {B H : ℝ → ℝ} (hC : 0 ≤ C)
    (hB : ∀ t, 0 ≤ B t) (hH : ∀ t, 0 ≤ H t)
    (hBi : IntervalIntegrable B volume a (a+n))
    (hBw : IntervalIntegrable (weight B) volume a (a+n))
    (hHw : IntervalIntegrable (weight H) volume (a+2) (a+n+2))
    (hLocal : ∀ j : ℕ, j<n → ∀ v ∈ Icc (a+j+2) (a+j+3),
      (∫ p in a+j..a+j+1, B p) ≤ C*H v) :
    (∫ p in a..a+n, weight B p) ≤ exp 3*C*(∫ v in a+2..a+n+2, weight H v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ) := by positivity
    have h₁ : a ≤ a+n := by linarith
    have h₂ : a+n ≤ a+n+1 := by linarith
    have h₃ : a+2 ≤ a+n+2 := by linarith
    have h₄ : a+n+2 ≤ a+n+3 := by linarith
    have he₁ : a+(↑(n+1):ℝ) = a+n+1 := by push_cast; ring
    have he₂ : a+(↑(n+1):ℝ)+2 = a+n+3 := by push_cast; ring
    rw [he₁] at hBi hBw
    rw [he₂] at hHw
    have hpB := slice_integrability hBi (h₁.trans h₂) h₁ le_rfl h₂
    have hpBw := slice_integrability hBw (h₁.trans h₂) h₁ le_rfl h₂
    have hpH := slice_integrability hHw (h₃.trans h₄) h₃ le_rfl h₄
    have hbB := slice_integrability hBi (h₁.trans h₂) h₂ h₁ le_rfl
    have hbBw := slice_integrability hBw (h₁.trans h₂) h₂ h₁ le_rfl
    have hbH := slice_integrability hHw (h₃.trans h₄) h₄ h₃ le_rfl
    have hP := ih hpB hpBw hpH (fun j hj => hLocal j (Nat.lt_succ_of_lt hj))
    have hE₃ : a+n+1+2 = a+n+3 := by ring
    have hBlock := weighted_block hC hB hH hbB hbBw hbH (hLocal n (Nat.lt_succ_self n))
    rw [he₁,hE₃,← intervalIntegral.integral_add_adjacent_intervals hpBw hbBw,
      ← intervalIntegral.integral_add_adjacent_intervals hpH hbH,mul_add]
    exact add_le_add hP hBlock

private theorem weighted_cauchy {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF₀ : ∀ r, 0 ≤ F r) (hG₀ : ∀ r, 0 ≤ G r)
    {a b : ℝ} (hab : a ≤ b) (hFi : IntervalIntegrable (weight F) volume a b)
    (hGi : IntervalIntegrable (weight G) volume a b) :
    (∫ r in a..b, weight (geometric F G) r) ≤
      √(∫ r in a..b, weight F r)*√(∫ r in a..b, weight G r) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let f := fun x => √(weight F x)
  let g := fun x => √(weight G x)
  have hnF x : 0 ≤ weight F x := mul_nonneg (exp_pos _).le (hF₀ x)
  have hnG x : 0 ≤ weight G x := mul_nonneg (exp_pos _).le (hG₀ x)
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq (by unfold f weight; fun_prop)).2 (by
    have he : (fun x => f x^2) = weight F := funext fun x => Real.sq_sqrt (hnF x)
    rw [he]
    exact hFi.1)
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq (by unfold g weight; fun_prop)).2 (by
    have he : (fun x => g x^2) = weight G := funext fun x => Real.sq_sqrt (hnG x)
    rw [he]
    exact hGi.1)
  have hpq : (2:ℝ).HolderConjugate 2 := (Real.holderConjugate_iff).2 (by norm_num)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hpq
    (ae_of_all _ fun _ => sqrt_nonneg _) (ae_of_all _ fun _ => sqrt_nonneg _)
    (by simpa using hf) (by simpa using hg)
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  have hm : (fun r => f r*g r) = weight (geometric F G) := by
    funext r
    simp only [f,g,weight,geometric,Real.sqrt_mul (exp_pos _).le]
    calc
      _ = (√(exp (-r)))^2*(√(F r)*√(G r)) := by ring
      _ = _ := by rw [Real.sq_sqrt (exp_pos _).le]
  rw [hm] at hh
  simpa only [← Real.sqrt_eq_rpow,Real.rpow_two,f,g,Real.sq_sqrt (hnF _),
    Real.sq_sqrt (hnG _)] using hh

theorem midpoint_cauchy {a C : ℝ} (n : ℕ) {B F G : ℝ → ℝ} (hC : 0 ≤ C)
    (hB : ∀ t, 0 ≤ B t) (hF : Measurable F) (hG : Measurable G)
    (hF₀ : ∀ t, 0 ≤ F t) (hG₀ : ∀ t, 0 ≤ G t)
    (hBi : IntervalIntegrable B volume a (a+n))
    (hBw : IntervalIntegrable (weight B) volume a (a+n))
    (hFw : IntervalIntegrable (weight F) volume (a+2) (a+n+2))
    (hGw : IntervalIntegrable (weight G) volume (a+2) (a+n+2))
    (hFGw : IntervalIntegrable (weight (geometric F G)) volume (a+2) (a+n+2))
    (hLocal : ∀ j : ℕ, j<n → ∀ v ∈ Icc (a+j+2) (a+j+3),
      (∫ p in a+j..a+j+1, B p) ≤ C*geometric F G v) :
    (∫ p in a..a+n, weight B p) ≤ exp 3*C*
      (√(∫ v in a+2..a+n+2, weight F v)*√(∫ v in a+2..a+n+2, weight G v)) := by
  refine (sum_weighted_blocks n hC hB (fun _ => by unfold geometric; positivity)
    hBi hBw hFGw hLocal).trans ?_
  apply mul_le_mul_of_nonneg_left (weighted_cauchy hF hG hF₀ hG₀ _ hFw hGw) (by positivity)
  have : 0 ≤ (n:ℝ) := by positivity
  linarith

end
end ColdStartV13.VisitMidpointAverage
