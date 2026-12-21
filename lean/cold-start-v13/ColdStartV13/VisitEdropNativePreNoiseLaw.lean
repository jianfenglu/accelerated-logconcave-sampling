import ColdStartV13.VisitEdropNativeImpulseMap
import ColdStartV13.VisitEdropNativeReadTransfer
import ColdStartV13.VisitEdropCurrentKernelRead

namespace ColdStartV13.VisitEdropNativePreNoiseLaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitEdropActualPreNoisePoint
open ColdStartV13.VisitEdropOriginalPairPack ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.RandomLengthDisintegration
noncomputable section
variable {h d : ℕ}
local notation "X" => Space d

/-- Actual Ω₁ native entropy impulse is the exact scheduled
pre-noise kernel at the same current length and historical state. -/
theorem actual (C : Data d) (hh : h≤C.k) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ) :
    VisitImpulseNativeExactClockTerms.impulseLaw C h ξ history jstep time g₁ g₂ =
      preNoiseKernel C.frame h ξ (jstep+1)
        (pastLengths (jstep+1) history,sampleLength (1/16) g₁ g₂) := by
  let F := C.frame
  let μ := VisitEdropNativeLawInput.source (h:=h) F ξ history jstep time g₁ g₂
  let P := phaseLaw F h ξ history (jstep+1)
  let : IsProbabilityMeasure μ :=
    VisitEdropNativeLawInput.probability (h:=h) F ξ history jstep time g₁ g₂
  have hμ : HasMoment μ := VisitEdropNativeLawInput.moment (h:=h) F ξ history jstep time g₁ g₂
  have hRead : Measurable (nativeRead F g₁ g₂ : State d (M C.p h)→X×X) :=
    VisitEdropActualPreNoiseMeasurable.actual C hh g₁ g₂ μ hμ
  have hIn : (P.prod (baseLaw C.p (h+1) d)).map
      (compiled g₁ g₂ : Input C.p (h+1) d→State d (M C.p h))=μ :=
    VisitEdropNativeLawInput.raw (h:=h) F C.p1 ξ history jstep time g₁ g₂
  exact (VisitEdropNativeImpulseMap.actual C hh ξ history jstep time g₁ g₂).trans
    ((to_beforeNoise F C.p1 g₁ g₂ P μ hRead hIn).trans
      (VisitEdropCurrentKernelRead.current F h ξ (jstep+1) history g₁ g₂).symm)

end
end ColdStartV13.VisitEdropNativePreNoiseLaw
#print axioms ColdStartV13.VisitEdropNativePreNoiseLaw.actual
