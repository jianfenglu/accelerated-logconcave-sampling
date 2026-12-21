import ColdStartV13.VisitImpulseNativeStaticLogMeas
import ColdStartV13.VisitImpulseNativeStaticSampleRead
import ColdStartV13.VisitImpulseNativeSampleOuterL1

namespace ColdStartV13.VisitImpulseNativeLocalOuterEndpoint
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitImpulseNativeTrueAvSource ColdStartV13.VisitImpulseNativeTypedCovector
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitGaussianDirection
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ExponentialSquareMoment ColdStartV13.OuterTableColumns
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def endpoint (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (v : Realization d×ℝ) : ℝ :=
  let s := sample step v.1
  let w := max 10 v.2
  ∫ x,∫ y,VisitImpulseNativeStaticPhaseLog.logAt C i a 1 (x,y)
    ∂law C (Λ.condKernel x) ζ s w ∂Λ.fst

/-- L¹ of the exact original outer local signed log close, on the
same Gaussian sample bank and precision bracket as the root. -/
theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hΛ : HasMoment Λ) (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) :
    Integrable (endpoint C Λ step i a ζ) ((baseMeasure d).prod (bracketMeasure (C.L:ℝ))) := by
  let f := VisitImpulseNativeTrueAvClock.logAt C i a 1
  have hf : Measurable f := VisitImpulseNativeStaticLogMeas.actual C i a 1
  have hb : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hI : Integrable f (joint C step Λ ζ) :=
    (VisitImpulseNativeTrueAvClock.endpoint C Λ hΛ step ζ i a hb).1
  have hM := VisitImpulseNativeSampleOuterL1.actual C step Λ ζ f hf hI
  refine hM.congr (ae_of_all _ fun v=>?_ )
  apply integral_congr_ae (ae_of_all _ fun x=>?_ )
  let s := sample step v.1
  let w := max 10 v.2
  let z : Param d := ((s,x),v.2)
  have hs : s∈Icc (0:ℝ) (1/16) :=
    sampleLength_small (readScalar v.1 step 0) (readScalar v.1 step 1)
  exact VisitImpulseNativeStaticSampleRead.actual C Λ i a ζ z s w (sRead_eq z hs) rfl

end
end ColdStartV13.VisitImpulseNativeLocalOuterEndpoint
#print axioms ColdStartV13.VisitImpulseNativeLocalOuterEndpoint.actual
