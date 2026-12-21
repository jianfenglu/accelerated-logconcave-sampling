import ColdStartV13.VisitTerminalEndpointPrecisionTonelli
namespace ColdStartV13.VisitTerminalBracketEndpointBudget
open Set Filter Real MeasureTheory
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 720000

/-- The original bracket and its normalized interval expression are
identical, including the actual endpoint density. -/
theorem bracket_eq {L:ℝ}(hL:1≤L)(f:ℝ→ℝ):
    (∫p,f p ∂bracketMeasure L)=average L f:=by
  have hN:=normalization_pos hL
  have ham:(10:ℝ)≤endPoint L:=by unfold endPoint;linarith
  have mW:Measurable (fun p:ℝ=>ENNReal.ofReal (exp (-p)/normalization L)):=by fun_prop
  rw [bracketMeasure,integral_withDensity_eq_integral_toReal_smul mW
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  unfold VisitPrecisionAverage.average
  rw [intervalIntegral.integral_of_le ham,←integral_div]
  apply integral_congr_ae
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (div_nonneg (exp_nonneg _) hN.le),smul_eq_mul]
  ring

/-- Exact +2 translation from the upper `B_(v+2)` back to the
manuscript bracket, with the actual tail paid by i_*. -/
theorem upper_shift {L S:ℝ}(hL:1≤L)(hS:0≤S)(f:ℝ→ℝ)(mf:Measurable f)(hf:∀p,0≤f p)
    (hB:∀p,f p≤(2:ℝ)^(20*L)*S):
    (∫p,f (p+2) ∂bracketMeasure L)≤exp 2*((∫p,f p ∂bracketMeasure L)+(2:ℝ)^(-4*L)*S):=by
  simp only [bracket_eq hL]
  refine (precision_translate_bound f mf hL (by norm_num : (0:ℝ)≤2) hf hB).trans ?_
  have hTail:=VisitMixedBracketTail.shifted_loss hL hS (le_refl ((2:ℝ)^(20*L)*S))
  nlinarith only [mul_le_mul_of_nonneg_left hTail (exp_pos 2).le]

/-- Same-law quantitative precision-and-h endgame. With genuine J_s,
K_s bounds from the direct and upper-window calculations, no new h or
p majorant is inserted. -/
theorem actual {L J K C:ℝ}(hL:1≤L)(hJ:0≤J)(hK:0≤K)(hC:0≤C)
    (P:ℝ→ℝ)(D:ℝ×ℝ→ℝ)(mD:Measurable D):
    let W:=fun h p:ℝ=>if h<1/p then |D (h,p)| else 0
    (∀p∈Ioc (10:ℝ) (endPoint L),P p=∫h in Ioo 0 (1/p), D (h,p)) →
    (∀h∈Ioc (0:ℝ) (1/10), Integrable (W h) (bracketMeasure L) ∧
      (∫p,W h p ∂bracketMeasure L)≤exp 2*J+C*sqrt J*sqrt (4*J+2*K)) →
    average L (fun p=>|P p|)≤(exp 2+2*C)*(J+sqrt (J*K)):=by
  intro W hP hW
  have hBound:0≤exp 2*J+C*sqrt J*sqrt (4*J+2*K):=by positivity
  obtain ⟨_,h⟩:=VisitTerminalEndpointPrecisionTonelli.actual L hL P D mD hBound hP hW
  rw [←bracket_eq hL]
  have hRoot:sqrt (4*J+2*K)≤2*sqrt J+2*sqrt K:=by
    have hA:=sq_sqrt (show 0≤4*J+2*K by positivity)
    have hB:=sq_sqrt hJ
    have hD:=sq_sqrt hK
    have hC₀:0≤2*sqrt J+2*sqrt K:=by positivity
    apply le_of_sq_le_sq _ hC₀
    nlinarith only [hA,hB,hD,hK,mul_nonneg (sqrt_nonneg J) (sqrt_nonneg K)]
  have hCross:sqrt J*sqrt K=sqrt (J*K):=(sqrt_mul hJ K).symm
  refine h.trans ?_
  calc
    _ ≤ exp 2*J+C*sqrt J*sqrt (4*J+2*K):=by linarith
    _ ≤ exp 2*J+C*sqrt J*(2*sqrt J+2*sqrt K):=
      add_le_add_right (mul_le_mul_of_nonneg_left hRoot (mul_nonneg hC (sqrt_nonneg J))) (exp 2*J)
    _ = exp 2*J+2*C*J+2*C*sqrt (J*K):=by
      have H:=sq_sqrt hJ
      calc
        _ = exp 2*J+2*C*(sqrt J)^2+2*C*(sqrt J*sqrt K):=by ring
        _ = _:=by rw [H,hCross]
    _ ≤ _:=by nlinarith only [mul_nonneg (exp_nonneg 2) (sqrt_nonneg (J*K))]
end
end ColdStartV13.VisitTerminalBracketEndpointBudget
#print axioms ColdStartV13.VisitTerminalBracketEndpointBudget.bracket_eq
#print axioms ColdStartV13.VisitTerminalBracketEndpointBudget.upper_shift
#print axioms ColdStartV13.VisitTerminalBracketEndpointBudget.actual
