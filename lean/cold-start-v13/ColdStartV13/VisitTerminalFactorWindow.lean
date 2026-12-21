import ColdStartV13.VisitInterpolatedMomentumLaw
namespace ColdStartV13.VisitTerminalFactorWindow
open Real
noncomputable section
/-- Manuscript §6.4. The padded upper windows really preserve the contraction. -/
theorem contraction {χ h p : ℝ} (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h)
    (hp : 10≤p) (hW : h*(p+2)≤3/2) :
    χ*h^2+(1-χ*h)^2/(p+2-χ)≤1/p := by
  have hp₀ : 0<p := by linarith
  have hD : 0<p+2-χ := by linarith
  have hnum : χ*h*p*(h*(p+2)-2)≤2-χ := by
    have ha : 0≤χ*h*p := mul_nonneg (mul_nonneg hχ hh) hp₀.le
    have hb : h*(p+2)-2≤0 := by linarith
    exact (mul_nonpos_of_nonneg_of_nonpos ha hb).trans (by linarith)
  apply (le_div_iff₀ hp₀).2
  field_simp
  nlinarith only [hnum]
theorem filled_variance {χ h p : ℝ} (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h)
    (hp : 10≤p) (hW : h*(p+2)≤3/2) :
    0≤1/p-χ*h^2 ∧ p/(1+p)*(1+χ*h^2+(1-χ*h)^2/(p+2-χ))≤1 := by
  have H := contraction hχ hχ₁ hh hp hW
  have hp₀ : 0<p := by linarith
  have hp₁ : 0<1+p := by linarith
  have hD : 0<p+2-χ := by linarith
  constructor
  · linarith [div_nonneg (sq_nonneg (1-χ*h)) hD.le]
  · rw [div_mul_eq_mul_div,div_le_iff₀ hp₁]
    have H' := (le_div_iff₀ hp₀).1 H
    linarith only [show p*(1+χ*h^2+(1-χ*h)^2/(p+2-χ))=p+(χ*h^2+(1-χ*h)^2/(p+2-χ))*p by ring,H']
end
end ColdStartV13.VisitTerminalFactorWindow
#print axioms ColdStartV13.VisitTerminalFactorWindow.filled_variance
