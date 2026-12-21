import ColdStartV13.ComparisonEndpointKernels
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Canonical versions of conditional relative entropy and log likelihood
that vary jointly with a general measurable family of source and reference
measures. They are not smooth representatives. -/
namespace ColdStartV13.KernelEntropyMeasurable
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
  [MeasurableSpace.CountableOrCountablyGenerated A E]
  (κ η : Kernel A E) [IsFiniteKernel κ] [IsFiniteKernel η]

def kernelLLR (z : A×E) : ℝ :=
  Real.log (Kernel.rnDeriv κ η z.1 z.2).toReal

omit [IsFiniteKernel κ] [IsFiniteKernel η] in
theorem kernelLLR_measurable : Measurable (kernelLLR κ η) :=
  Real.measurable_log.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal

theorem kernelLLR_ae (a : A) (hAC : κ a ≪ η a) :
    (fun z => kernelLLR κ η (a,z)) =ᵐ[κ a] llr (κ a) (η a) := by
  filter_upwards [hAC.ae_eq (Kernel.rnDeriv_eq_rnDeriv_measure (κ:=κ) (η:=η) (a:=a))] with z hz
  exact congrArg (fun t : ℝ≥0∞ => Real.log t.toReal) hz

theorem kernelAC_measurableSet : MeasurableSet {a : A | κ a ≪ η a} := by
  have hEq : {a : A | κ a ≪ η a} =
      (fun a => Kernel.singularPart κ η a univ) ⁻¹' {0} := by
    ext a
    change (κ a ≪ η a) ↔ Kernel.singularPart κ η a univ = 0
    rw [← Kernel.singularPart_eq_zero_iff_absolutelyContinuous κ η a,Measure.measure_univ_eq_zero]
  rw [hEq]
  exact (Kernel.measurable_coe _ MeasurableSet.univ) (measurableSet_singleton _)

theorem kernelKL_measurable : Measurable (fun a => klDiv (κ a) (η a)) := by
  classical
  let f : A×E→ℝ≥0∞ := fun z => ENNReal.ofReal (klFun (Kernel.rnDeriv κ η z.1 z.2).toReal)
  have hf : Measurable f := (measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
  have he : (fun a => klDiv (κ a) (η a)) =
      Set.piecewise {a : A | κ a ≪ η a} (fun a => ∫⁻ z, f (a,z) ∂η a) (fun _ => ⊤) := by
    funext a
    rw [klDiv_eq_lintegral_klFun]
    change (if _ then _ else _) = if _ then _ else _
    by_cases ha : κ a ≪ η a
    · rw [ite_eq_left ha,ite_eq_left (show a ∈ {a : A | κ a ≪ η a} from ha)]
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ:=κ) (η:=η) (a:=a)] with z hz
      simp [f,hz]
    · rw [ite_eq_right ha,ite_eq_right (show a ∉ {a : A | κ a ≪ η a} from ha)]
  rw [he]
  exact (hf.lintegral_kernel_prod_right' (κ:=η)).piecewise (kernelAC_measurableSet κ η) measurable_const

end
end ColdStartV13.KernelEntropyMeasurable

