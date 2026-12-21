import ColdStartV13.ComparisonEndpointKernels

namespace ColdStartV13.VisitEdropCurrentKernelRead
open MeasureTheory ProbabilityTheory
open ColdStartV13.PhysicalLengthReplay ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ComparisonLengthContinuous ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitOuterArithmetic
noncomputable section

variable {p d : ℕ} {q L : ℝ}

/-- The current sampled pair is separate from the past scalar lengths.
Both the incoming phase and all of its old draws are literally unchanged. -/
theorem current (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (history : ℕ→ℝ×ℝ) (g₁ g₂ : ℝ) :
    preNoiseKernel F n ξ j (pastLengths j history,sampleLength (1/16) g₁ g₂) =
      beforeNoiseLaw (phaseLaw F n ξ history j) (baseLaw p (n+1) d)
        (length g₁ g₂) (frozenImpulse F n g₁ g₂) := by
  unfold preNoiseKernel beforeNoiseLaw
  rw [parameterMap_apply,phaseInputKernel_apply,pastKernel_eq_frozenPhase]
  congr 1
  funext z
  unfold paramPreNoise
  rw [show sampleLength (1/16) g₁ g₂ / 2 = length g₁ g₂ by unfold length; ring]
  exact congrArg (beforeNoise (length g₁ g₂) · z)
    (funext (impulseAtLength_actual F n g₁ g₂))

/-- Exact j=0 pre-noise source, independently of the history and ξ.
This is only a law identity, not an entropy estimate for the entrance. -/
theorem entrance (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (g₁ g₂ : ℝ) :
    preNoiseKernel F n ξ 0 (pastLengths 0 history,sampleLength (1/16) g₁ g₂) =
      beforeNoiseLaw (seedLaw d) (baseLaw p (n+1) d)
        (length g₁ g₂) (frozenImpulse F n g₁ g₂) :=
  current F n ξ 0 history g₁ g₂

end
end ColdStartV13.VisitEdropCurrentKernelRead
#print axioms ColdStartV13.VisitEdropCurrentKernelRead.current
#print axioms ColdStartV13.VisitEdropCurrentKernelRead.entrance
