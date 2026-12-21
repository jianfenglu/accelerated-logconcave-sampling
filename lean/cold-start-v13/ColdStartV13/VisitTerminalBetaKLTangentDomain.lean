import ColdStartV13.VisitTerminalBetaGaussianMassMeasure
import ColdStartV13.SourceGaussianTails

namespace ColdStartV13.VisitTerminalBetaKLTangentDomain
open Real MeasureTheory
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Uniform KL-tangent domination for the actual δρ and log fields
after the native fibre marginal. Local Gaussian constants are purely
qualitative; no additional price or per-fibre score bound is asserted. -/
theorem actual (m : Measure E) (hm : HasGaussianMass m)
    (A B c : ℝ) (hA : 0≤A) (hB : 0≤B) (hc : 0<c)
    (δ L : ℝ→E→ℝ) (D : Set ℝ)
    (hδ : ∀t∈D,∀ z,‖δ t z‖≤A*exp (-c*‖z‖^2))
    (hL : ∀t∈D,∀ z,‖L t z‖≤B*(1+‖z‖^2)) :
    ∃ G : E→ℝ,Integrable G m ∧
      ∀ z t,t∈D→‖δ t z*L t z‖≤G z := by
  obtain ⟨C,hC,hPoly⟩ := ColdStartV13.SourceGaussianTails.polynomial_absorbed_in_gaussian hc 2
  refine ⟨fun z=>(A*B*C)*exp (-(c/2)*‖z‖^2),
    (hm (c/2) (by positivity)).const_mul _,?_⟩
  intro z t ht
  have hNorm : 1+‖z‖^2≤(1+‖z‖)^2 := by nlinarith only [norm_nonneg z]
  rw [norm_mul]
  calc
    _ ≤ (A*exp (-c*‖z‖^2))*(B*(1+‖z‖^2)) :=
      mul_le_mul (hδ t ht z) (hL t ht z) (norm_nonneg _) (by positivity)
    _ = (A*B)*((1+‖z‖^2)*exp (-c*‖z‖^2)) := by ring
    _ ≤ (A*B)*((1+‖z‖)^2*exp (-c*‖z‖^2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hNorm (exp_pos _).le) (mul_nonneg hA hB)
    _ ≤ _ := by
      change _ ≤ (A*B*C)*exp (-(c/2)*‖z‖^2)
      rw [mul_assoc (A*B) C]
      exact mul_le_mul_of_nonneg_left (hPoly _ (norm_nonneg _)) (mul_nonneg hA hB)

end
end ColdStartV13.VisitTerminalBetaKLTangentDomain
#print axioms ColdStartV13.VisitTerminalBetaKLTangentDomain.actual
