import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Composition.RadonNikodym

namespace ColdStartV13.VisitTerminalConditionalKLLoss

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
noncomputable section

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace.CountablyGenerated B]

/-- The conditional KL from the chain rule is the mean of the actual
fibre KLs. This works for regular conditional measures on the
orthogonal complement as well as the position shear. -/
theorem conditional_loss (ν : Measure A) [IsFiniteMeasure ν]
    (κ η : Kernel A B) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hAc : ∀ᵐ x ∂ν, κ x ≪ η x) :
    klDiv (ν ⊗ₘ κ) (ν ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂ν := by
  rw [klDiv_eq_lintegral_klFun_of_ac (Measure.absolutelyContinuous_compProd_right_iff.mpr hAc)]
  let f : A×B→ℝ≥0∞ := fun p => ENNReal.ofReal (klFun ((κ.rnDeriv η p.1 p.2).toReal))
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp <| measurable_klFun.comp
      (ENNReal.measurable_toReal.comp (Kernel.measurable_rnDeriv κ η))
  calc
    _ = ∫⁻ p, f p ∂(ν ⊗ₘ η) := by
      apply lintegral_congr_ae
      filter_upwards [rnDeriv_measure_compProd_right ν κ η] with p hp
      change ENNReal.ofReal (klFun (((ν ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p).toReal))=f p
      rw [hp]
    _ = ∫⁻ x, ∫⁻ y, f (x,y) ∂η x ∂ν := Measure.lintegral_compProd hf
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hAc] with x hx
      rw [klDiv_eq_lintegral_klFun_of_ac hx]
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ:=κ) (η:=η) (a:=x)] with y hy
      change ENNReal.ofReal (klFun ((κ.rnDeriv η x y).toReal))=
        ENNReal.ofReal (klFun (((κ x).rnDeriv (η x) y).toReal))
      rw [hy]

/-- Conditional LSI applied on the original reference fibres, then
pooled against the retained input law. The joint KL decomposition
has the retained marginal exactly, with no later approximation. -/
theorem priced_projection (ν r : Measure A) [IsFiniteMeasure ν] [IsFiniteMeasure r]
    (κ η : Kernel A B) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hAc : ∀ᵐ x ∂ν, κ x ≪ η x) (F : A→ℝ≥0∞)
    (hF : ∀ᵐ x ∂ν, klDiv (κ x) (η x) ≤ (ENNReal.ofReal (1/2))*F x)
    (hMeas : Measurable F) :
    klDiv (ν ⊗ₘ κ) (r ⊗ₘ η) = klDiv ν r + (∫⁻ x, klDiv (κ x) (η x) ∂ν) ∧
    (∫⁻ x, klDiv (κ x) (η x) ∂ν) ≤ (ENNReal.ofReal (1/2))*(∫⁻ x, F x ∂ν) := by
  constructor
  · rw [klDiv_compProd_eq_add,conditional_loss ν κ η hAc]
  · exact (lintegral_mono_ae hF).trans_eq (lintegral_const_mul _ hMeas)

#print axioms conditional_loss
#print axioms priced_projection
end
end ColdStartV13.VisitTerminalConditionalKLLoss
