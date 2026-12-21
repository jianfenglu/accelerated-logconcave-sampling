import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

namespace ColdStartV13.VisitConditionalAdjointTransport
open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory
noncomputable section

variable {X O : Type*} [MeasurableSpace X] [MeasurableSpace O]

/-- Transfer the a.e. conditional nonnegative energy bound to the
same physical joint law, proving integrability of the cost being bounded. -/
theorem conditional_nonnegative_energy (ν : Measure O) [SFinite ν]
    (κ : Kernel O X) [IsSFiniteKernel κ] (D B : O × X → ℝ)
    (hDm : Measurable D) (hD : ∀ z, 0 ≤ D z)
    (hBI : Integrable B (ν ⊗ₘ κ))
    (hF : ∀ᵐ o ∂ν, Integrable (fun x => D (o,x)) (κ o) ∧
      (∫ x, D (o,x) ∂κ o) ≤ ∫ x, B (o,x) ∂κ o) :
    Integrable D (ν ⊗ₘ κ) ∧ (∫ z, D z ∂(ν ⊗ₘ κ)) ≤ ∫ z, B z ∂(ν ⊗ₘ κ) := by
  have hBold := hBI.integral_compProd
  have hM : StronglyMeasurable (fun o => ∫ x, D (o,x) ∂κ o) :=
    hDm.stronglyMeasurable.integral_kernel_prod_right'
  have hDom : Integrable (fun o => ∫ x, D (o,x) ∂κ o) ν := hBold.mono'
    hM.aestronglyMeasurable (hF.mono fun o ho => by
      rw [Real.norm_of_nonneg (integral_nonneg fun x => hD (o,x))]
      exact ho.2)
  have hDI : Integrable D (ν ⊗ₘ κ) := by
    refine (Measure.integrable_compProd_iff hDm.aestronglyMeasurable).mpr ⟨hF.mono fun _ h => h.1,?_⟩
    simpa only [Real.norm_of_nonneg (hD _)] using hDom
  refine ⟨hDI, ?_⟩
  rw [Measure.integral_compProd hDI, Measure.integral_compProd hBI]
  exact integral_mono_ae hDom hBold (hF.mono fun _ h => h.2)

/-- Reindex the observation-first disintegration back to the manuscript's
position-first joint law. The equality is the actual disintegration, not
a comparison of norms under different measures. -/
theorem conditional_nonnegative_energy_swapped (μ : Measure (X × O))
    (ν : Measure O) [SFinite ν] (κ : Kernel O X) [IsSFiniteKernel κ]
    (hμ : μ = (ν ⊗ₘ κ).map Prod.swap)
    (D B : X × O → ℝ) (hDm : Measurable D) (hD : ∀ z, 0 ≤ D z)
    (hBm : Measurable B) (hBI : Integrable B μ)
    (hF : ∀ᵐ o ∂ν, Integrable (fun x => D (x,o)) (κ o) ∧
      (∫ x, D (x,o) ∂κ o) ≤ ∫ x, B (x,o) ∂κ o) :
    Integrable D μ ∧ (∫ z, D z ∂μ) ≤ ∫ z, B z ∂μ := by
  rw [hμ] at hBI ⊢
  have hB := (integrable_map_measure hBm.aestronglyMeasurable measurable_swap.aemeasurable).mp hBI
  obtain ⟨hI,hBound⟩ := conditional_nonnegative_energy ν κ (D ∘ Prod.swap) (B ∘ Prod.swap)
    (hDm.comp measurable_swap) (fun _ => hD _) hB hF
  refine ⟨(integrable_map_measure hDm.aestronglyMeasurable measurable_swap.aemeasurable).mpr hI,?_⟩
  rw [integral_map measurable_swap.aemeasurable hDm.aestronglyMeasurable,
    integral_map measurable_swap.aemeasurable hBm.aestronglyMeasurable]
  exact hBound

end
end ColdStartV13.VisitConditionalAdjointTransport

