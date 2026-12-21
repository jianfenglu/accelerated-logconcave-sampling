import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A scalar linear inequality or equality on a conditional matrix
integrand survives the genuine Bochner average, even on exceptional
fibres where Lean's nonintegrable default is zero. -/
namespace ColdStartV13.VisitClockLinearForms

open MeasureTheory Filter
noncomputable section
variable {Z F : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem conditional_linear_lower (ν : Measure Z) [IsFiniteMeasure ν]
    (K : Z → F) (L : F →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M) (hν : ν.real Set.univ ≤ 1)
    (hLo : ∀ᵐ z ∂ν, -M ≤ L (K z)) :
    -M ≤ L (∫ z, K z ∂ν) := by
  by_cases hI : Integrable K ν
  · rw [←L.integral_comp_comm hI]
    have hL : Integrable (fun z => L (K z)) ν := L.integrable_comp hI
    have hB := integral_mono_ae (integrable_const (μ:=ν) (-M)) hL hLo
    have hMass : -M ≤ ∫ _ : Z, -M ∂ν := by
      rw [integral_const,smul_eq_mul,mul_neg,neg_le_neg_iff]
      exact mul_le_of_le_one_left hM hν
    exact hMass.trans hB
  · rw [integral_undef hI,map_zero]
    exact neg_nonpos.mpr hM

theorem conditional_linear_zero (ν : Measure Z) (K : Z → F) (L : F →L[ℝ] ℝ)
    (hz : ∀ᵐ x ∂ν, L (K x) = 0) :
    L (∫ z, K z ∂ν) = 0 := by
  by_cases hI : Integrable K ν
  · rw [←L.integral_comp_comm hI]
    exact integral_eq_zero_of_ae hz
  · rw [integral_undef hI,map_zero]

end
end ColdStartV13.VisitClockLinearForms
