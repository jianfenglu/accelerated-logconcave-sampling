import ColdStartV13.SourceGaussianTails

namespace ColdStartV13.VisitTerminalBetaGaussianPolynomialSplit
open Real
open ColdStartV13.SourceGaussianTails
noncomputable section

/-- The relative row tangent's explicit quadratic factor is absorbed
separately in the *original* old and observed Gaussian factors. This
leaves a strictly positive Gaussian decay in both variables. -/
theorem actual {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ∃ K > (0:ℝ),∀ t o,0≤t→0≤o →
      (1+t+o)^2*exp (-a*t^2-b*o^2) ≤ K*exp (-(a/2)*t^2-(b/2)*o^2) := by
  obtain ⟨Kt,hKt,ht⟩ := polynomial_absorbed_in_gaussian ha 2
  obtain ⟨Ko,hKo,ho⟩ := polynomial_absorbed_in_gaussian hb 2
  refine ⟨Kt*Ko,mul_pos hKt hKo,?_⟩
  intro t o ht₀ ho₀
  have hp : 1+t+o≤(1+t)*(1+o) := by nlinarith only [mul_nonneg ht₀ ho₀]
  calc
    _ ≤ ((1+t)*(1+o))^2*exp (-a*t^2-b*o^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 2) (exp_pos _).le
    _ = ((1+t)^2*exp (-a*t^2))*((1+o)^2*exp (-b*o^2)) := by
      rw [sub_eq_add_neg,exp_add,mul_pow]
      ring
    _ ≤ (Kt*exp (-(a/2)*t^2))*(Ko*exp (-(b/2)*o^2)) :=
      mul_le_mul (ht _ ht₀) (ho _ ho₀) (by positivity) (by positivity)
    _ = _ := by rw [sub_eq_add_neg,exp_add]; ring

end
end ColdStartV13.VisitTerminalBetaGaussianPolynomialSplit
#print axioms ColdStartV13.VisitTerminalBetaGaussianPolynomialSplit.actual
