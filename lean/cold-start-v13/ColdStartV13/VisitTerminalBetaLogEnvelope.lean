import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ColdStartV13.VisitTerminalBetaLogEnvelope
open Real
noncomputable section

/-- Two-sided absolute Gaussian bounds yield a uniform quadratic
log-likelihood estimate. Constants here are strictly local in the
gain; they are used for differentiation, not the manuscript rates. -/
theorem abs_log {f A B a b r : ℝ}
    (hA : 0<A) (hB : 0<B) (ha : 0≤a) (hb : 0≤b) (hf : 0<f)
    (hl : A*exp (-a*r^2)≤f) (hu : f≤B*exp (-b*r^2)) :
    |log f| ≤ |log A|+|log B|+(a+b)*r^2 := by
  have h₁ := log_le_log (mul_pos hA (exp_pos _)) hl
  have h₂ := log_le_log hf hu
  rw [log_mul hA.ne' (exp_pos _).ne',log_exp] at h₁
  rw [log_mul hB.ne' (exp_pos _).ne',log_exp] at h₂
  have h₃ := mul_nonneg ha (sq_nonneg r)
  have h₄ := mul_nonneg hb (sq_nonneg r)
  apply abs_le.mpr
  constructor
  · nlinarith only [h₁,h₄,neg_abs_le (log A),abs_nonneg (log B)]
  · nlinarith only [h₂,h₃,h₄,le_abs_self (log B),abs_nonneg (log A)]

/-- The stationary original Gibbs--Gaussian reference and the moving
actual marginal have uniform local log-ratio growth. No pointwise
conditional density bounded away from zero is postulated. -/
theorem ratio {f g A B C D a b c d r : ℝ}
    (hA : 0<A) (hB : 0<B) (hC : 0<C) (hD : 0<D)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hf : 0<f) (hg : 0<g)
    (hfl : A*exp (-a*r^2)≤f) (hfu : f≤B*exp (-b*r^2))
    (hgl : C*exp (-c*r^2)≤g) (hgu : g≤D*exp (-d*r^2)) :
    |log f-log g|≤|log A|+|log B|+|log C|+|log D|+(a+b+c+d)*r^2 := by
  have h₁ := abs_log hA hB ha hb hf hfl hfu
  have h₂ := abs_log hC hD hc hd hg hgl hgu
  have h₃ := abs_sub (log f) (log g)
  nlinarith only [h₁,h₂,h₃]

end
end ColdStartV13.VisitTerminalBetaLogEnvelope
#print axioms ColdStartV13.VisitTerminalBetaLogEnvelope.ratio
