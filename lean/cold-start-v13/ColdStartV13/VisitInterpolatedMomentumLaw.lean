import ColdStartV13.VisitScaledPrecisionGain
import ColdStartV13.VisitGainFamilyObservation

/-! Match the manuscript's genuine interpolated read
β⟨e+h d₀,B⟩ + β√(1/p−χh²)G to the precise scaled-gain observation of
one fixed latent conditional row, and identify its exact OU clock.
The prior argument is the retained-fibre law of that raw row. -/
namespace ColdStartV13.VisitInterpolatedMomentumLaw
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitGainFamilyObservation
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Γ" => (stdGaussian (V I))

def normalizedPrior (μ : Measure (V I)) (χ h : ℝ) : Measure (V I) :=
  μ.map (fun x => (√(1+χ*h^2))⁻¹ • x)

def interpolatedRow (χ h p : ℝ) (z : V I×V I) : V I :=
  √(p/(1+p)) • (z.1 + √(1/p-χ*h^2) • z.2)

def interpolatedLaw (μ : Measure (V I)) (χ h p : ℝ) : Measure (V I) :=
  (μ.prod Γ).map (interpolatedRow χ h p)

theorem interpolated_noise_eq {χ h p : ℝ} (hχ : 0 ≤ χ) (hp : 10 ≤ p) :
    scaledNoise χ h p = (p/(1+p))*(1/p-χ*h^2) := by
  have hp₀ : 0 < p := by linarith
  have hD : 0 < 1+p := by linarith
  rw [scaledNoise,scaled_gain_sq hχ hp]
  field_simp
  ring

theorem interpolated_row_eq {χ h p : ℝ} (hχ : 0 ≤ χ) (hp : 10 ≤ p) (z : V I×V I) :
    interpolatedRow χ h p z =
      scaledGain χ h p • ((√(1+χ*h^2))⁻¹ • z.1) + √(scaledNoise χ h p) • z.2 := by
  have hs : 0 < √(1+χ*h^2) := by positivity
  have hp₀ : 0 < p := by linarith
  have hD : 0 < 1+p := by linarith
  have hβ : 0 ≤ p/(1+p) := by positivity
  rw [interpolatedRow,interpolated_noise_eq hχ hp,sqrt_mul hβ,smul_add,smul_smul,smul_smul,scaledGain]
  have hsc : (√(1+χ*h^2)*√(p/(1+p)))*(√(1+χ*h^2))⁻¹ = √(p/(1+p)) := by
    field_simp
  rw [hsc]

theorem interpolated_law_eq_gainLaw (μ : Measure (V I)) [IsProbabilityMeasure μ] {χ h p : ℝ}
    (hχ : 0 ≤ χ) (hp : 10 ≤ p) :
    interpolatedLaw μ χ h p = gainLaw (normalizedPrior μ χ h) (scaledGain χ h p) := by
  let Y := fun y : V I => (√(1+χ*h^2))⁻¹ • y
  have hY : Measurable Y := by unfold Y; fun_prop
  unfold interpolatedLaw normalizedPrior gainLaw
  rw [show (Measure.map Y μ).prod Γ = (μ.prod Γ).map (Prod.map Y id) by
    simpa only [Measure.map_id] using (Measure.map_prod_map μ Γ hY measurable_id),
    Measure.map_map (by fun_prop) (hY.prodMap measurable_id)]
  congr 1
  funext z
  exact interpolated_row_eq hχ hp z

theorem scaled_gain_mono {χ h p v : ℝ} (_hχ : 0 ≤ χ) (hp : 10 ≤ p) (hpv : p ≤ v) :
    scaledGain χ h p ≤ scaledGain χ h v := by
  have hDp : 0 < 1+p := by linarith
  have hDv : 0 < 1+v := by linarith
  have hβ : p/(1+p) ≤ v/(1+v) := by
    apply (div_le_div_iff₀ hDp hDv).mpr
    nlinarith
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hβ) (sqrt_nonneg _)

theorem interpolated_lower_law_observedPair (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ h p v : ℝ} (hχ : 0 ≤ χ) (hχ₁ : χ ≤ 128/127)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (hp : 10 ≤ p) (hpv : p ≤ v) (hWin : h*(v+2) ≤ 3/2) :
    interpolatedLaw μ χ h p =
      ((interpolatedLaw μ χ h v).prod Γ).map (observedPair (ouPrecisionClock 0 v p)) := by
  have hv := hp.trans hpv
  have hW : h*(p+2) ≤ 3/2 := (mul_le_mul_of_nonneg_left (by linarith) hh).trans hWin
  have hB := scaled_gain_bounds hχ hχ₁ hh hh₁ hv hWin
  have hB₁ : scaledGain χ h v ≤ 1 := by
    have hN : 0 < scaledNoise χ h v := by
      have hD : 0 < 1+v := by linarith
      exact (by positivity : 0 < 3/(4*(1+v))).trans_le hB.2.2.1
    unfold scaledNoise at hN
    nlinarith [sq_nonneg (scaledGain χ h v-1)]
  let ν := normalizedPrior μ χ h
  let : IsProbabilityMeasure ν := by
    unfold ν normalizedPrior
    exact (Measure.isProbabilityMeasure_map_iff
      (show AEMeasurable (fun x : V I => (√(1+χ*h^2))⁻¹ • x) μ from by fun_prop)).mpr inferInstance
  have hP := (scaled_gain_bounds hχ hχ₁ hh hh₁ hp hW).1
  have hh₀ := gain_lower_law_observedPair ν hP (scaled_gain_mono hχ hp hpv) hB₁
  dsimp only at hh₀
  rw [scaled_clock_eq hχ hp hv] at hh₀
  rw [interpolated_law_eq_gainLaw μ hχ hp,interpolated_law_eq_gainLaw μ hχ hv]
  exact hh₀

end
end ColdStartV13.VisitInterpolatedMomentumLaw

open ColdStartV13.VisitInterpolatedMomentumLaw
#print axioms interpolated_law_eq_gainLaw
#print axioms interpolated_lower_law_observedPair
