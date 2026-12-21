import ColdStartV13.VisitTerminalProjectionPrecisionAverage
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ColdStartV13.VisitTerminalProjectionEndpoint

open Real MeasureTheory Set
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitTerminalProjectionPrecisionAverage
noncomputable section

/-- The two-projection precision endpoint has the polynomial prefactor
from the exact gain clock. The original 2^(20L) crude entropy envelope
still buys an i_* tail despite that prefactor. -/
theorem end_price {L S B : ℝ} (hL : 1≤L) (hS : 0≤S)
    (hB : B≤(2:ℝ)^(20*L)*S) :
    (2*(1+endPoint L)^2*exp (1-100*L))*B ≤ (2:ℝ)^(-4*L)*S := by
  let K := 2*(1+endPoint L)^2
  have hK : 0≤K := by dsimp [K]; positivity
  have hLL : 0≤L := by linarith
  have hLP : L≤exp L := by linarith [Real.add_one_le_exp L]
  have hP : 1+endPoint L≤111*exp L := by
    calc
      _ ≤ 111*L := by unfold endPoint; linarith
      _ ≤ _ := by linarith
  have hP₀ : 0≤1+endPoint L := by unfold endPoint; linarith
  have hK' : K≤(2:ℝ)^ (15:ℝ)*exp (2*L) := by
    calc
      _ ≤ 2*(111*exp L)^2 := by
        dsimp only [K]
        gcongr
      _ = 24642*exp (2*L) := by rw [show 2*L=L+L by ring,exp_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        norm_num [Real.rpow_natCast]
  have hLog : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (K*exp (1-100*L))*((2:ℝ)^(20*L)*S) :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg hK (exp_pos _).le)
    _ ≤ ((2:ℝ)^ (15:ℝ)*exp (2*L)*exp (1-100*L))*((2:ℝ)^(20*L)*S) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' (exp_pos _).le)
      positivity
    _ = (exp (log 2*15+2*L+(1-100*L)+log 2*(20*L)))*S := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
        Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      simp only [exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hS
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      apply exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_right hLog hLL
      linarith

theorem average_with_iStar (D dD F : ℝ→ℝ) {L S : ℝ} (hL : 1≤L) (hS : 0≤S)
    (hD : Continuous D) (hderiv : ∀ p∈Ioo 10 (endPoint L),HasDerivAt D (dD p) p)
    (hi : IntervalIntegrable dD volume 10 (endPoint L))
    (hn : ∀ p ∈ Icc 10 (endPoint L),0≤D p)
    (hu : D (endPoint L)≤(2:ℝ)^(20*L)*S)
    (hF : ∀ p ∈ Icc 10 (endPoint L),F p = 2*(1+p)^2*dD p) :
    average L F ≤ 2*(1+endPoint L)^2*average L D+(2:ℝ)^(-4*L)*S := by
  have hb : 0≤(2:ℝ)^(20*L)*S := by positivity
  refine (average_dissipation D dD F hL hD hderiv hi hn hb hu hF).trans ?_
  rw [mul_add, ← mul_assoc]
  exact add_le_add le_rfl (end_price hL hS le_rfl)

#print axioms end_price
#print axioms average_with_iStar
end
end ColdStartV13.VisitTerminalProjectionEndpoint
