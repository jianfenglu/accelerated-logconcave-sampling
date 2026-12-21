import ColdStartV13.VisitEdropActualPostNoise
import ColdStartV13.KernelEntropyMeasurable

namespace ColdStartV13.VisitEdropPostNoiseKernel
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ComparisonMomentStep
open ColdStartV13.PhysicalLengthReplay ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitOuterArithmetic
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.KernelEntropyMeasurable
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}
local notation "X" => Space d

def observe (j : ℕ) (ξ : ℝ) (z : HistoryLength j × (Phase d × Phase d)) : Phase d :=
  physicalNoises (z.1.2/2) ξ z.2

theorem observe_measurable (j : ℕ) (ξ : ℝ) : Measurable (observe (d:=d) j ξ) := by
  unfold observe physicalNoises
  fun_prop

/-- Measurable original post-refresh phase at fixed completed past and
current scalar length. The new independent pair is the literal seedLaw. -/
def postNoiseKernel (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Kernel (HistoryLength j) (Phase d) :=
  parameterMap (preNoiseKernel F n ξ j ×ₖ Kernel.const (HistoryLength j) (seedLaw d))
    (observe j ξ) (observe_measurable j ξ)

instance postNoiseKernel_markov (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsMarkovKernel (postNoiseKernel F n ξ j) := by
  unfold postNoiseKernel
  infer_instance

theorem eval (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ) (a : HistoryLength j) :
    postNoiseKernel F n ξ j a = noisyPhase (preNoiseKernel F n ξ j a) (a.2/2) ξ := by
  unfold postNoiseKernel
  rw [parameterMap_apply,Kernel.prod_apply,Kernel.const_apply]
  rfl

theorem actual (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (history : ℕ→ℝ×ℝ) (g₁ g₂ : ℝ) :
    postNoiseKernel F n ξ j (pastLengths j history,sampleLength (1/16) g₁ g₂) =
      phaseLaw F n ξ (Function.update history j (g₁,g₂)) (j+1) := by
  rw [eval,VisitEdropActualPostNoise.current F n ξ j history g₁ g₂]
  have h : sampleLength (1/16) g₁ g₂ / 2 = length g₁ g₂ := by unfold length; ring
  rw [h]

def reference (π : Measure X) [IsProbabilityMeasure π] (j : ℕ) :
    Kernel (HistoryLength j) (Phase d) :=
  heatParameterKernel (Kernel.const (HistoryLength j) π) (fun a=>1-(a.2/2)^2)
    (by fun_prop) ×ₖ Kernel.const (HistoryLength j) (stdGaussian X)

instance reference_markov (π : Measure X) [IsProbabilityMeasure π] (j : ℕ) :
    IsMarkovKernel (reference π j) := by unfold reference; infer_instance

theorem reference_eval (π : Measure X) [IsProbabilityMeasure π] (j : ℕ) (a : HistoryLength j) :
    reference π j a = (heatLaw π (1-(a.2/2)^2)).prod (stdGaussian X) := by
  unfold reference
  rw [Kernel.prod_apply,heatParameterKernel_apply,Kernel.const_apply,Kernel.const_apply]

def afterEntropy (F : Frame p q L X) (n : ℕ) (ξ : ℝ)
    (π : Measure X) (j : ℕ) (a : HistoryLength j) : ℝ≥0∞ :=
  klDiv (postNoiseKernel F n ξ j a) ((heatLaw π 1).prod (stdGaussian X))

def beforeEntropy (F : Frame p q L X) (n : ℕ) (ξ : ℝ)
    (π : Measure X) [IsProbabilityMeasure π] (j : ℕ) (a : HistoryLength j) : ℝ≥0∞ :=
  klDiv (preNoiseKernel F n ξ j a) (reference π j a)

theorem afterEntropy_measurable (F : Frame p q L X) (n : ℕ) (ξ : ℝ)
    (π : Measure X) [IsProbabilityMeasure π] (j : ℕ) : Measurable (afterEntropy F n ξ π j) := by
  let : IsProbabilityMeasure (heatLaw π 1) := isProbabilityMeasure_heatLaw _ _
  let K := Kernel.const (HistoryLength j) ((heatLaw π 1).prod (stdGaussian X))
  have h := kernelKL_measurable (postNoiseKernel F n ξ j) K
  exact h

theorem beforeEntropy_measurable (F : Frame p q L X) (n : ℕ) (ξ : ℝ)
    (π : Measure X) [IsProbabilityMeasure π] (j : ℕ) : Measurable (beforeEntropy F n ξ π j) :=
  kernelKL_measurable (preNoiseKernel F n ξ j) (reference π j)

end
end ColdStartV13.VisitEdropPostNoiseKernel
#print axioms ColdStartV13.VisitEdropPostNoiseKernel.actual
#print axioms ColdStartV13.VisitEdropPostNoiseKernel.reference_eval
#print axioms ColdStartV13.VisitEdropPostNoiseKernel.afterEntropy_measurable
#print axioms ColdStartV13.VisitEdropPostNoiseKernel.beforeEntropy_measurable
