import ColdStartV13.VisitImpulseNativeTrueAvClock

namespace ColdStartV13.VisitImpulseNativeStaticLogMeas
open MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeTrueAvClock
open ColdStartV13.VisitImpulseNativeTrueAvRead ColdStartV13.VisitImpulsePhysicalFibreDefect
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Bare measurable specialization to one actual clock slice; the
paid L¹ of that slice is separately named in the native endpoint. -/
theorem actual (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) (b : ℝ) :
    Measurable (logAt C i a b) := by
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  let k : ℝ×(X×(X×X))→ℝ := fun z=>defect C.frame hr.1 hr.2 z.1 z.2
  let j : Param d×Raw C→ℝ×(X×(X×X)) := fun z=>(b,render C i a z)
  have hk : Measurable k := VisitImpulseNativeClockJointMeas.full C hr.1 hr.2
  have hj : Measurable j := measurable_const.prodMk (render_meas C i a)
  change Measurable (k ∘ j)
  exact hk.comp hj

end
end ColdStartV13.VisitImpulseNativeStaticLogMeas
#print axioms ColdStartV13.VisitImpulseNativeStaticLogMeas.actual
