import ColdStartV13.VisitImpulseLocalClockTimePrice
import Mathlib.MeasureTheory.Integral.Prod

/-! Signed cumulative clock quadrature on one fixed joint source measure.
The index H may contain all length, position and precision variables together.
No product or independence hypothesis is placed on their law. -/
namespace ColdStartV13.VisitImpulseLocalSignedClockQuadrature
open Set MeasureTheory Finset
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.VisitGrid ColdStartV13.VisitController
open scoped ENNReal
noncomputable section

variable {H : Type*} [MeasurableSpace H]

/-- Fubini before taking absolute values: rho is the original complete
conditional tape law and its entries are not split into independent marginals. -/
theorem prefix_swap (ρ : Measure H) [SFinite ρ] (u : ℝ) (F : H → ℝ → ℝ)
    (hI : Integrable (Function.uncurry F)
      (ρ.prod (volume.restrict (Ioc (0:ℝ) u)))) :
    (∫ h, (∫ t in Ioc (0:ℝ) u, F h t) ∂ρ) =
      ∫ t in Ioc (0:ℝ) u, ∫ h, F h t ∂ρ :=
  integral_integral_swap hI

theorem signed_prefix (f : ℝ → ℝ) (u : ℝ)
    (hf : IntegrableOn f (Ioc (0:ℝ) u)) :
    ENNReal.ofReal |∫ t in Ioc (0:ℝ) u, f t| ≤
      ∫⁻ t in Ioc (0:ℝ) u, ENNReal.ofReal |f t| := by
  calc
    _ ≤ ENNReal.ofReal (∫ t in Ioc (0:ℝ) u, |f t|) :=
      ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
    _ = _ := ofReal_integral_eq_lintegral_ofReal hf.abs
      (ae_of_all _ (fun _ => abs_nonneg _))

/-- Bound the averaged absolute value of each already signed clock prefix.
The absolute value is outside the signed prefix integral. Apply this to
a signed fibre expectation after proving its same-law equality and
integrability, never to the pre-IBP integrand. -/
theorem integrated (μ : Measure H) [SFinite μ] (p : ℕ) (hp : 1 ≤ p)
    (F : H → ℝ → ℝ)
    (hF : Measurable (fun z : H × ℝ => F z.1 z.2))
    (hI : ∀ᵐ h ∂μ, IntegrableOn (F h) (Ioc (0:ℝ) 1)) :
    (∫⁻ h, ∑ j : Clock p, ENNReal.ofReal (clenshawCurtis (gridN p) j) *
      ENNReal.ofReal |∫ t in Ioc (0:ℝ) (node ((2^p)^2) j), F h t| ∂μ)
      ≤ ∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ h, ENNReal.ofReal |F h t| ∂μ := by
  have hM : Measurable (fun z : H × ℝ => ENNReal.ofReal |F z.1 z.2|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hF)
  calc
    _ ≤ (∫⁻ h, (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal |F h t|) ∂μ) := by
      apply lintegral_mono_ae
      filter_upwards [hI] with h hh
      calc
        _ ≤ ∑ j : Clock p, ENNReal.ofReal (clenshawCurtis (gridN p) j) *
              (∫⁻ t in Ioc (0:ℝ) (node ((2^p)^2) j), ENNReal.ofReal |F h t|) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_right (signed_prefix (F h) _
            (hh.mono_set (Ioc_subset_Ioc_right (node_mem_unitInterval ((2^p)^2) j).2))) _
        _ ≤ _ := VisitImpulseLocalClockTimePrice.cumulative p hp
          (fun t => ENNReal.ofReal |F h t|)
    _ = _ := lintegral_lintegral_swap (μ := μ)
      (ν := volume.restrict (Ioc (0:ℝ) 1)) hM.aemeasurable

end
end ColdStartV13.VisitImpulseLocalSignedClockQuadrature

#print axioms ColdStartV13.VisitImpulseLocalSignedClockQuadrature.prefix_swap
#print axioms ColdStartV13.VisitImpulseLocalSignedClockQuadrature.signed_prefix
#print axioms ColdStartV13.VisitImpulseLocalSignedClockQuadrature.integrated
