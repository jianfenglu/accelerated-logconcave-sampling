import ColdStartV13.VisitActualWeightedLikelihoodEnvelope
import ColdStartV13.VisitGaussianAbsoluteDensityIntegrable

namespace ColdStartV13.VisitActualGaussianScoreEnvelope
open MeasureTheory ProbabilityTheory Set Filter Real
open ColdStartV13.VisitRetainedPositionScore (derivativeEnvelope)
open ColdStartV13.VisitActualWeightedLikelihoodEnvelope (actual_weighted_likelihood_envelope)
open ColdStartV13.VisitGaussianAbsoluteDensityIntegrable (integrable_gaussian_absolute_density)
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open scoped ENNReal Topology
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

def stdDensity (o : F) : ℝ :=
  (Real.sqrt (2*Real.pi))⁻¹ ^ Module.finrank ℝ F * exp (-‖o‖^2/2)

theorem stdGaussian_eq_density :
    stdGaussian F = (volume : Measure F).withDensity (fun o => ENNReal.ofReal (stdDensity o)) := by
  simpa [stdDensity] using (map_sqrt_smul_stdGaussian_eq_withDensity (E:=F) 1 zero_lt_one)

theorem actual_gaussian_score_envelope (ℓ : E → F → ℝ) (x : E) (y : F)
    {t : ℝ} (ht : 0 < t) {s : Set E} (hs : s ∈ 𝓝 x) {a C D : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hD : 0 ≤ D) (n : ℕ)
    (hLm : ∀ x' ∈ s, Measurable (ℓ x'))
    (hDm : AEStronglyMeasurable (fun o => fderiv ℝ (fun x' => ℓ x' o) x) (stdGaussian F))
    (hL : ∀ x' ∈ s, ∀ o, stdDensity o * exp (ℓ x' o) ≤ C*exp (-a*‖o‖^2))
    (hDpoly : ∀ x' ∈ s, ∀ o, ‖fderiv ℝ (fun z => ℓ z o) x'‖ ≤ D*(1+‖o‖)^n) :
    derivativeEnvelope (stdGaussian F) ℓ t y x := by
  rw [stdGaussian_eq_density] at hDm ⊢
  exact actual_weighted_likelihood_envelope volume stdDensity
    (by unfold stdDensity; fun_prop) (fun _ => by unfold stdDensity; positivity)
    ℓ x y ht hs ha hC hD n (integrable_gaussian_absolute_density ha) hLm hDm hL hDpoly

end
end ColdStartV13.VisitActualGaussianScoreEnvelope
