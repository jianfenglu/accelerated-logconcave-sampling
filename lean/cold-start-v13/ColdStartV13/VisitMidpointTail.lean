import ColdStartV13.VisitMidpointAverage

/-!
# Normalized midpoint comparison with the exact terminal tail

With L integral there are exactly 100L unit intervals. The theorem
uses the one-observation inequality as an explicit premise and completes
the normalization and endpoint compensation in the global average.
-/

namespace ColdStartV13.VisitMidpointTail

open MeasureTheory Set Real VisitPrecisionAverage VisitMidpointAverage

noncomputable section

def endpointError (L B : ℝ) : ℝ := 2*exp (1-100*L)*B

private theorem upper_interval_eq_shift (L : ℝ) (F : ℝ → ℝ) :
    (∫ v in (12:ℝ)..endPoint L+2, weight F v) =
      exp (-2)*normalization L*average L (fun p => F (p+2)) ∨ normalization L = 0 := by
  by_cases hZ : normalization L = 0
  · exact Or.inr hZ
  left
  have hI : (∫ v in (12:ℝ)..endPoint L+2, weight F v) =
      ∫ p in (10:ℝ)..endPoint L, weight F (p+2) := by
    rw [intervalIntegral.integral_comp_add_right]
    norm_num
  rw [hI,VisitPrecisionAverage.average]
  rw [mul_assoc,mul_div_cancel₀ _ hZ,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  change exp (-(r+2))*F (r+2) = exp (-2)*(exp (-r)*F (r+2))
  rw [← mul_assoc,← Real.exp_add,show -(r+2) = -2 + -r by ring]

theorem normalized_midpoint_tail (L : ℕ) (hL : 1 ≤ L) {B F G : ℝ → ℝ}
    {C BF BG : ℝ} (hC : 0 ≤ C)
    (hB : ∀ t, 0 ≤ B t) (hF : Measurable F) (hG : Measurable G)
    (hF₀ : ∀ t, 0 ≤ F t) (hG₀ : ∀ t, 0 ≤ G t)
    (hFcap : ∀ t, F t ≤ BF) (hGcap : ∀ t, G t ≤ BG)
    (hBi : IntervalIntegrable B volume 10 (endPoint L))
    (hBw : IntervalIntegrable (weight B) volume 10 (endPoint L))
    (hFw : IntervalIntegrable (weight F) volume 12 (endPoint L+2))
    (hGw : IntervalIntegrable (weight G) volume 12 (endPoint L+2))
    (hFGw : IntervalIntegrable (weight (geometric F G)) volume 12 (endPoint L+2))
    (hLocal : ∀ j : ℕ, j<100*L → ∀ v ∈ Icc ((10:ℝ)+j+2) (10+j+3),
      (∫ p in (10:ℝ)+j..10+j+1, B p) ≤ C*geometric F G v) :
    average L B ≤ exp 3*C*
      (√(average L F+endpointError L BF)*√(average L G+endpointError L BG)) := by
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hZ := normalization_pos hLr
  have hEnd : endPoint L = 10+((100*L:ℕ):ℝ) := by unfold endPoint; push_cast; rfl
  have hMid := midpoint_cauchy (a:=10) (100*L) hC hB hF hG hF₀ hG₀
    (by rwa [← hEnd]) (by rwa [← hEnd])
    (by rw [← hEnd,show (10:ℝ)+2=12 by norm_num]; exact hFw)
    (by rw [← hEnd,show (10:ℝ)+2=12 by norm_num]; exact hGw)
    (by rw [← hEnd,show (10:ℝ)+2=12 by norm_num]; exact hFGw) hLocal
  rw [← hEnd] at hMid
  norm_num at hMid
  have hFshift := (upper_interval_eq_shift (L:ℝ) F).resolve_right hZ.ne'
  have hGshift := (upper_interval_eq_shift (L:ℝ) G).resolve_right hZ.ne'
  rw [hFshift,hGshift] at hMid
  have hS := mul_pos (exp_pos (-2)) hZ
  rw [Real.sqrt_mul hS.le,Real.sqrt_mul hS.le] at hMid
  have hEq : ∀ x y : ℝ, √(exp (-2)*normalization L)*√x*
        (√(exp (-2)*normalization L)*√y) = (exp (-2)*normalization L)*(√x*√y) := by
    intro x y
    calc
      _ = (√(exp (-2)*normalization L))^2*(√x*√y) := by ring
      _ = _ := by rw [Real.sq_sqrt hS.le]
  rw [hEq] at hMid
  have hAvgF := precision_translate_bound F hF hLr (C:=2) (by norm_num) hF₀ hFcap
  have hAvgG := precision_translate_bound G hG hLr (C:=2) (by norm_num) hG₀ hGcap
  have hFupper : average L (fun p => F (p+2)) ≤ exp 2*(average L F+endpointError L BF) := by
    refine hAvgF.trans_eq ?_
    unfold endpointError
    ring
  have hGupper : average L (fun p => G (p+2)) ≤ exp 2*(average L G+endpointError L BG) := by
    refine hAvgG.trans_eq ?_
    unfold endpointError
    ring
  change (∫ p in (10:ℝ)..endPoint L, weight B p)/normalization L ≤ _
  refine (div_le_div_of_nonneg_right hMid hZ.le).trans ?_
  calc
    _ ≤ exp 3*C*((exp (-2)*normalization L)*
        (√(exp 2*(average L F+endpointError L BF))*√(exp 2*(average L G+endpointError L BG))))/
          normalization L := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul (exp_pos 2).le,Real.sqrt_mul (exp_pos 2).le]
      have hE : exp (-2)*exp 2 = 1 := by rw [← Real.exp_add]; norm_num
      have hs : (√(exp 2))^2 = exp 2 := Real.sq_sqrt (exp_pos 2).le
      calc
        _ = exp 3*C*(exp (-2)*(√(exp 2))^2)*
            (√(average L F + endpointError L BF)*√(average L G + endpointError L BG)) := by
          field_simp
        _ = _ := by rw [hs,hE,mul_one]

end
end ColdStartV13.VisitMidpointTail
