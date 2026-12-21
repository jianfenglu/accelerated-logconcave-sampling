/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Adapted excerpts from TauCetiProject/TauCeti, v4.37.0, revision
8da081f38942c3b2b4930ac863f772106d6ef9d8, under Apache-2.0.
TauCeti/InformationTheory/KullbackLeibler/ChainRule.lean
Only the kernel chain rule and its prerequisites are retained.
-/
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace ProbabilityTheory.Kernel

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {κ η : Kernel α β}
  [MeasurableSpace.CountableOrCountablyGenerated α β] [IsFiniteKernel κ] [IsFiniteKernel η]

/-- Where `κ a ≪ η a`, the relative entropy of `κ a` against `η a` is the integral of `klFun` of
the jointly measurable kernel Radon–Nikodym derivative `κ.rnDeriv η`. -/
theorem klDiv_eq_lintegral_klFun_of_ac {a : α} (h : κ a ≪ η a) :
    klDiv (κ a) (η a) = ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂η a := by
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac h]
  refine lintegral_congr_ae ?_
  filter_upwards [rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
  rw [hb]

variable (κ η) in
/-- The relative entropy `a ↦ klDiv (κ a) (η a)` of two finite kernels is measurable when the
target is countably generated or the source is countable. -/
@[fun_prop]
theorem measurable_klDiv : Measurable fun a ↦ klDiv (κ a) (η a) := by
  classical
  have h : (fun a ↦ klDiv (κ a) (η a)) = fun a ↦
      if κ a ≪ η a then ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂η a else ∞ := by
    ext a
    split_ifs with ha
    · exact klDiv_eq_lintegral_klFun_of_ac ha
    · exact klDiv_of_not_ac ha
  rw [h]
  refine Measurable.ite (measurableSet_absolutelyContinuous κ η) ?_ measurable_const
  exact Measurable.lintegral_kernel_prod_right
    (measurable_klFun.comp (measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal

end ProbabilityTheory.Kernel

namespace ColdStartV13.TauCetiPort

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ ν : Measure α}
  {κ η : Kernel α β}

section CompProd

variable [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- The relative entropy of two composition-products with the same first marginal is the
average of the relative entropies of the two kernels. -/
theorem klDiv_compProd_right [IsFiniteMeasure μ] [IsFiniteKernel κ] [IsFiniteKernel η] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  by_cases h : ∀ᵐ a ∂μ, κ a ≪ η a
  · rw [klDiv_eq_lintegral_klFun_of_ac (Measure.absolutelyContinuous_compProd_right_iff.2 h)]
    calc ∫⁻ p, ENNReal.ofReal (klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η)
      _ = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
        rw [hp]
      _ = ∫⁻ a, ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂η a ∂μ :=
        Measure.lintegral_compProd
          (measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
      _ = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [h] with a ha
        rw [Kernel.klDiv_eq_lintegral_klFun_of_ac ha]
  · -- Both sides are infinite: the kernels fail to be absolutely continuous on a set of
    -- positive `μ`-measure, where the integrand is `∞`.
    rw [klDiv_of_not_ac (mt Measure.absolutelyContinuous_compProd_right_iff.1 h), eq_comm]
    exact lintegral_eq_top_of_measure_eq_top_ne_zero (Kernel.measurable_klDiv κ η).aemeasurable
      fun h0 ↦ h (ae_iff.2 (measure_mono_null (fun a ha ↦ klDiv_of_not_ac ha) h0))

/-- **Chain rule** for relative entropy, with the conditional term written as the average of the
relative entropies of the two kernels:
`klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ`. -/
theorem klDiv_compProd_eq_add_lintegral [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ]
    [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_right]

end CompProd
end ColdStartV13.TauCetiPort
