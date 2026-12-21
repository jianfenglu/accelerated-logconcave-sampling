import ColdStartV13.VisitImpulseNativeStaticPhaseLog

namespace ColdStartV13.VisitImpulseNativeStaticSampleRead
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitImpulseNativeTrueAvSource
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- On the original parameter support, the exact same raw finite
tape test computes both the fixed static mean and the sampled
endpoint, retaining the actual X and both clock parameters. -/
theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (h : Param d) (s p : ℝ) (hs : sRead h=s) (hp : pRead h=p) :
    (∫ y,VisitImpulseNativeTrueAvClock.logAt C i a 1 (h,y) ∂tape C Λ ζ h)=
      ∫ y,VisitImpulseNativeStaticPhaseLog.logAt C i a 1 (h.1.2,y)
        ∂VisitImpulseNativeTypedCovector.law C (Λ.condKernel h.1.2) ζ s p := by
  have hK : tape C Λ ζ h=
      VisitImpulseNativeTypedCovector.law C (Λ.condKernel h.1.2) ζ s p := by
    rw [tape_apply,hs,hp]
  rw [hK]
  rfl

end
end ColdStartV13.VisitImpulseNativeStaticSampleRead
#print axioms ColdStartV13.VisitImpulseNativeStaticSampleRead.actual
