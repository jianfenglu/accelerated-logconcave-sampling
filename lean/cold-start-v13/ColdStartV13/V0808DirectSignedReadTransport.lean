import ColdStartV13.StandardAxiomAudit
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Upgrade an exact positive-test transport to a signed pre-bracket transport.
The left-hand source is the original fitted chart; the right-hand source is
the native history/kernel disintegration. The integrability cost is measured
on that same native tape, not on a different signed aggregate. -/
namespace ColdStartV13.V0808DirectSignedReadTransport
open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {A X Y Q : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Q]

theorem actual (μ : Measure A) (ν : Measure X) [SFinite ν] (κ : Kernel X Y) [IsSFiniteKernel κ]
    (o : A→Q) (n : X×Y→Q) (ho : Measurable o) (hn : Measurable n)
    (hRead : ∀ f : Q→ℝ≥0∞,Measurable f→(∫⁻a,f (o a) ∂μ)=∫⁻x,∫⁻y,f (n (x,y)) ∂κ x ∂ν) :
    μ.map o=(ν ⊗ₘ κ).map n ∧ ∀ g : Q→ℝ,Measurable g→
      (Integrable (g ∘ o) μ ↔ Integrable (g ∘ n) (ν ⊗ₘ κ)) ∧
      (Integrable (g ∘ n) (ν ⊗ₘ κ) →
        (∫a,g (o a) ∂μ)=∫x,∫y,g (n (x,y)) ∂κ x ∂ν) := by
  have he : μ.map o=(ν ⊗ₘ κ).map n := by
    refine Measure.ext_of_lintegral _ (fun f hf=>?_ )
    rw [lintegral_map hf ho,lintegral_map hf hn]
    exact (hRead f hf).trans (Measure.lintegral_compProd (hf.comp hn)).symm
  refine ⟨he,?_⟩
  intro g hg
  constructor
  · rw [←integrable_map_measure hg.aestronglyMeasurable ho.aemeasurable,
      ←integrable_map_measure hg.aestronglyMeasurable hn.aemeasurable,he]
  · intro hI
    calc
      (∫a,g (o a) ∂μ)=(∫q,g q ∂μ.map o) :=
        (integral_map ho.aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫q,g q ∂(ν ⊗ₘ κ).map n := by rw [he]
      _ = ∫w,g (n w) ∂ν ⊗ₘ κ := integral_map hn.aemeasurable hg.aestronglyMeasurable
      _ = ∫x,∫y,g (n (x,y)) ∂κ x ∂ν := Measure.integral_compProd hI

end
end ColdStartV13.V0808DirectSignedReadTransport

#assert_standard_axioms ColdStartV13.V0808DirectSignedReadTransport.actual
#print axioms ColdStartV13.V0808DirectSignedReadTransport.actual
