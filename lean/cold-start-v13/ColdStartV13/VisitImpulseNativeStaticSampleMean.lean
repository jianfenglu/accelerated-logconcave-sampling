import ColdStartV13.VisitImpulseNativeParamKernelMean
import ColdStartV13.VisitImpulseNativeStaticLogMeas
import ColdStartV13.VisitImpulseNativeStaticSupportRead

namespace ColdStartV13.VisitImpulseNativeStaticSampleMean
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.OuterTableColumns
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitImpulseNativeTrueAvSource ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianDirection ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitImpulseNativeTrueAvRead
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The original physical fixed-length signed means that occur in
the static entropy inequality average to the exact joint endpoint
mean used in the continuity-equation FTC. This uses integrability
of the actual log itself, already proved on the very same tape. -/
theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hΛ : HasMoment Λ) (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) :
    (∫ z,VisitImpulseNativeTrueAvClock.logAt C i a 1 z ∂joint C step Λ ζ) =
      ∫ s,∫ p,∫ x,∫ y,VisitImpulseNativeStaticPhaseLog.logAt C i a 1 (x,y)
        ∂VisitImpulseNativeTypedCovector.law C (Λ.condKernel x) ζ s p
          ∂Λ.fst ∂bracketMeasure (C.L:ℝ) ∂VisitLengthDensity.law d step := by
  let f := VisitImpulseNativeTrueAvClock.logAt C i a 1
  have hf : Measurable f := VisitImpulseNativeStaticLogMeas.actual C i a 1
  have hb : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hI : Integrable f (joint C step Λ ζ) :=
    (VisitImpulseNativeTrueAvClock.endpoint C Λ hΛ step ζ i a hb).1
  exact (VisitImpulseNativeParamKernelMean.actual C Λ step ζ f hf hI).trans
    (VisitImpulseNativeStaticSupportRead.actual C Λ step i a ζ)

end
end ColdStartV13.VisitImpulseNativeStaticSampleMean
#print axioms ColdStartV13.VisitImpulseNativeStaticSampleMean.actual
