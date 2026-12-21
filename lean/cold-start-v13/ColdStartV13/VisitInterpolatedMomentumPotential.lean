import ColdStartV13.VisitInterpolatedMomentumLaw
import ColdStartV13.VisitGainFamilyPotential

/-! The genuine two-projection interpolated observation has the smooth
momentum potential and Q lower bound used by the spectral test. -/
namespace ColdStartV13.VisitInterpolatedMomentumPotential
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GaussianGibbsIBP
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.VisitGainFamilyPotential
noncomputable section
variable {I : Type*} [Fintype I]

def interpolatedPotential (μ : Measure (V I)) (χ h p : ℝ) : V I → ℝ :=
  gainPotential (normalizedPrior μ χ h) (scaledGain χ h p)

theorem interpolated_momentum_curvature (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ h p : ℝ} (hχ : 0 ≤ χ) (hχ₁ : χ ≤ 128/127)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (hp : 10 ≤ p) (hWin : h*(p+2) ≤ 3/2) :
    let W := interpolatedPotential μ χ h p
    ContDiff ℝ 2 W ∧ Integrable (fun x => exp (-W x)) (volume : Measure (V I)) ∧
      interpolatedLaw μ χ h p = gibbs W ∧
      ∀ x z : V I, -(2*p)*‖z‖^2 ≤ ‖z‖^2 - fderiv ℝ (fderiv ℝ W) x z z := by
  let ν := normalizedPrior μ χ h
  have : IsProbabilityMeasure ν := by
    unfold ν normalizedPrior
    exact (Measure.isProbabilityMeasure_map_iff
      (show AEMeasurable (fun x : V I => (√(1+χ*h^2))⁻¹ • x) μ from by fun_prop)).mpr inferInstance
  obtain ⟨_,_,hN,hI⟩ := scaled_gain_bounds hχ hχ₁ hh hh₁ hp hWin
  have hD : 0 < 1+p := by linarith
  have hP : 0 < scaledNoise χ h p := (by positivity : 0 < 3/(4*(1+p))).trans_le hN
  let a := scaledGain χ h p
  have hPos : 0 < 1-a^2 := hP
  obtain ⟨hInt,hG⟩ := gainPotential_eq_gibbs ν hPos
  refine ⟨gainPotential_contDiff ν hPos,hInt,?_,fun x z => ?_⟩
  · rw [interpolated_law_eq_gainLaw μ hχ hp]
    exact hG
  · exact gainPotential_relative_lower ν hPos hI x z

end
end ColdStartV13.VisitInterpolatedMomentumPotential

open ColdStartV13.VisitInterpolatedMomentumPotential
#print axioms interpolated_momentum_curvature
