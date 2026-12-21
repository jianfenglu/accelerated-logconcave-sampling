import ColdStartV13.ComparisonEndpointDensities
import ColdStartV13.KineticReferencePair
import ColdStartV13.KernelEntropyMeasurable
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! The Gaussian endpoint entropy loss terms are measurable on the
actual history and clock, and are bounded in mean by the pre-noise
entropy. The latter must come from the separate visit analysis. -/
namespace ColdStartV13.ComparisonEntropySchedule
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.KineticReferencePair
open ColdStartV13.KernelEntropyMeasurable ColdStartV13.HeatEndpoint
open ColdStartV13.HeatLawSemigroup ColdStartV13.HeatTail
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {p d : ℕ} {q L : ℝ}

def preNoiseReference (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ) :
    Kernel (HistoryLength j) (Space d×Space d) :=
  heatParameterKernel (Kernel.const (HistoryLength j) π) (fun a => 1-(a.2/2)^2)
    (by fun_prop) ×ₖ Kernel.const (HistoryLength j) (stdGaussian (Space d))

instance preNoiseReference_markov (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ) :
    IsMarkovKernel (preNoiseReference π j) := by unfold preNoiseReference; infer_instance

theorem preNoiseReference_apply (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ)
    (a : HistoryLength j) :
    preNoiseReference π j a = (heatLaw π (1-(a.2/2)^2)).prod (stdGaussian (Space d)) := by
  unfold preNoiseReference
  rw [Kernel.prod_apply,heatParameterKernel_apply,Kernel.const_apply,Kernel.const_apply]

def preNoiseEntropy (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ) (a : HistoryLength j) : ℝ≥0∞ :=
  klDiv (preNoiseKernel F n ξ j a) (preNoiseReference π j a)

theorem preNoiseEntropy_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ) :
    Measurable (preNoiseEntropy F n ξ π j) :=
  kernelKL_measurable (preNoiseKernel F n ξ j) (preNoiseReference π j)

def endpointZReference (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ) :
    Kernel (HistoryLengthVariance j) (Space d) :=
  letI : IsProbabilityMeasure (heatLaw π 1) := isProbabilityMeasure_heatLaw π 1
  heatParameterKernel (Kernel.const (HistoryLengthVariance j) (heatLaw π 1))
    Prod.snd measurable_snd

instance endpointZReference_markov (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ) :
    IsMarkovKernel (endpointZReference π j) := by
  let : IsProbabilityMeasure (heatLaw π 1) := isProbabilityMeasure_heatLaw π 1
  unfold endpointZReference
  infer_instance

def endpointZEntropy (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ) (a : HistoryLengthVariance j) : ℝ≥0∞ :=
  klDiv ((comparisonEndpointKernel F n ξ j).fst a) (endpointZReference π j a)

theorem endpointZEntropy_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ) :
    Measurable (endpointZEntropy F n ξ π j) :=
  kernelKL_measurable ((comparisonEndpointKernel F n ξ j).fst) (endpointZReference π j)

set_option maxHeartbeats 700000 in
theorem endpointZEntropy_le_preNoise (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ) (a : HistoryLengthVariance j)
    (hb : 0 ≤ a.1.2/2) (hbU : (a.1.2/2)^2 ≤ 1) (hu : 0 ≤ a.2) :
    endpointZEntropy F n ξ π j a ≤ preNoiseEntropy F n ξ π j a.1 := by
  let b := a.1.2/2
  let ρ := heatLaw π (1-b^2)
  let β := preNoiseKernel F n ξ j a.1
  let : IsProbabilityMeasure (heatLaw π 1) := isProbabilityMeasure_heatLaw π 1
  let : IsProbabilityMeasure ρ := isProbabilityMeasure_heatLaw π _
  let : IsProbabilityMeasure β := inferInstance
  have hRef : heatLaw ρ (b^2) = heatLaw π 1 := by
    unfold ρ
    rw [heatLaw_add π (sub_nonneg.mpr hbU) (sq_nonneg b)]
    congr 1
    ring
  have hA := physical_endpoint_entropy_le β ρ hb hu
  rw [physicalEndpointLaw_eq β hb hu,hRef] at hA
  let : IsProbabilityMeasure (endpointLaw β b a.2) := by
    unfold endpointLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  let : IsProbabilityMeasure (endpointReference (heatLaw π 1) b a.2) := by
    let : IsProbabilityMeasure (heatLaw (heatLaw π 1) a.2) := isProbabilityMeasure_heatLaw _ _
    unfold endpointReference
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hD := klDiv_map_le (endpointLaw β b a.2) (endpointReference (heatLaw π 1) b a.2)
    (measurable_fst (α:=Space d) (β:=Space d))
  unfold endpointZEntropy preNoiseEntropy
  rw [Kernel.fst_apply,comparisonEndpointKernel_apply,preNoiseReference_apply]
  change klDiv (endpointLaw β b a.2).fst (endpointZReference π j a) ≤ _
  have he : endpointZReference π j a = (endpointReference (heatLaw π 1) b a.2).fst := by
    unfold endpointZReference
    rw [heatParameterKernel_apply,Kernel.const_apply,(endpointReference_marginals (heatLaw π 1) hb hu).1]
  rw [he]
  exact hD.trans hA

theorem endpointZEntropy_mean_le (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ)
    (η : Measure (HistoryLength j)) [IsProbabilityMeasure η]
    (clock : Kernel (HistoryLength j) ℝ) [IsMarkovKernel clock]
    (hSupp : ∀ᵐ a ∂η ⊗ₘ clock,
      0 ≤ a.1.2/2 ∧ (a.1.2/2)^2 ≤ 1 ∧ 0 ≤ a.2) :
    (∫⁻ a, endpointZEntropy F n ξ π j a ∂η ⊗ₘ clock) ≤
      ∫⁻ a, preNoiseEntropy F n ξ π j a ∂η := by
  refine (lintegral_mono_ae (f:=endpointZEntropy F n ξ π j)
    (g:=preNoiseEntropy F n ξ π j ∘ Prod.fst) ?_).trans_eq ?_
  · filter_upwards [hSupp] with a ha
    exact endpointZEntropy_le_preNoise F n ξ π j a ha.1 ha.2.1 ha.2.2
  · rw [Measure.lintegral_compProd ((preNoiseEntropy_measurable F n ξ π j).comp measurable_fst)]
    simp [lintegral_const,measure_univ]

theorem endpointZEntropy_real_integrable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ)
    (η : Measure (HistoryLength j)) [IsProbabilityMeasure η]
    (clock : Kernel (HistoryLength j) ℝ) [IsMarkovKernel clock]
    (hSupp : ∀ᵐ a ∂η ⊗ₘ clock,
      0 ≤ a.1.2/2 ∧ (a.1.2/2)^2 ≤ 1 ∧ 0 ≤ a.2)
    (hFin : (∫⁻ a, preNoiseEntropy F n ξ π j a ∂η) ≠ ⊤) :
    Integrable (fun a => (endpointZEntropy F n ξ π j a).toReal) (η ⊗ₘ clock) := by
  have hB := endpointZEntropy_mean_le F n ξ π j η clock hSupp
  have hT : (∫⁻ a, endpointZEntropy F n ξ π j a ∂η ⊗ₘ clock) ≠ ⊤ :=
    ne_of_lt (hB.trans_lt (lt_top_iff_ne_top.mpr hFin))
  have hM := endpointZEntropy_measurable F n ξ π j
  apply (lintegral_ofReal_ne_top_iff_integrable hM.ennreal_toReal.aestronglyMeasurable
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).1
  refine ne_of_lt ((lintegral_mono (fun a => ENNReal.ofReal_toReal_le : ∀ a,
    ENNReal.ofReal (endpointZEntropy F n ξ π j a).toReal ≤ endpointZEntropy F n ξ π j a)).trans_lt ?_)
  exact lt_top_iff_ne_top.mpr hT

end
end ColdStartV13.ComparisonEntropySchedule

