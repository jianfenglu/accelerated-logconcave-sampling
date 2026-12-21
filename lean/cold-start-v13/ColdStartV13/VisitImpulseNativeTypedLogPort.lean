import ColdStartV13.VisitImpulseNativeTypedCovector
import ColdStartV13.VisitImpulseNativeCutoffPort
import ColdStartV13.VisitImpulseNativeClockJacobian

namespace ColdStartV13.VisitImpulseNativeTypedLogPort
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeFullLog
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.LocalZeroGainBlock
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X × X

/-- The physical W/G port of the actual Φ⁰ chart, at fixed earlier centre. -/
def jac (C : Data d) (u : C.ClockChoice) (x : X) (i : Root C.p) (a : Prefix C.p C.H) :
    Raw C → (B →L[ℝ] B) :=
  let l := List.ofFn a.2
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j := nodeSlot C i a
  fun y => fderiv ℝ (fun z : B => phi0 C.frame hr.1 hr.2 (u i a) (center C.frame x i.val l y,z))
    (pair j y)

/-- The literal Gibbs log-loss cut off in the physical pair directions. -/
def loss (C : Data d) (u : C.ClockChoice) (μ : Measure X) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s w : ℝ) : Raw C → ℝ :=
  let l := List.ofFn a.2
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j := nodeSlot C i a
  let β := gain w
  let e := full β (retained C.p C.H ζ s)
  test C hr.1 hr.2 (u i a) x i.val l j (arrayV μ β e)

theorem jac_le (C : Data d) (u : C.ClockChoice) (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (y : Raw C) : ‖jac C u x i a y‖ ≤ (2 : ℝ) := by
  let l := List.ofFn a.2
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  exact VisitImpulseNativeClockJacobian.bound C hr.1 hr.2 (u i a)
    (center C.frame x i.val l y) (pair (nodeSlot C i a) y)

theorem loss_smooth (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (s : ℝ) {w : ℝ} (hw : 10 ≤ w) : ContDiff ℝ 1 (loss C u μ x i a ζ s w) := by
  let l := List.ofFn a.2
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let β := gain w
  let e := full β (retained C.p C.H ζ s)
  have hβ : β^2 < 1 := (physical_gain hw).2.2
  have h := VisitImpulseNativeFullLog.smooth C hr.1 hr.2 (u i a) x i.val l
    (nodeSlot C i a) μ hβ e
  exact h.of_le (by norm_num)

/-- Definitional bookkeeping for the original supported derivative;
the hard part remains the previously checked `NativeCutoffPort.along`. -/
theorem derivative (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (s : ℝ) {w : ℝ} (hw : 10 ≤ w) (y : Raw C) (b : B) :
    fderiv ℝ (loss C u μ x i a ζ s w) y (putPair (nodeSlot C i a) b) =
      (input C μ ζ s w (nodeSlot C i a) + lag C u μ x i a ζ s w) y (jac C u x i a y b) := by
  have h := VisitImpulseNativeCutoffPort.along C u μ x i a ζ (s:=s) (p:=w) hw y b
  exact h

end
end ColdStartV13.VisitImpulseNativeTypedLogPort
#print axioms ColdStartV13.VisitImpulseNativeTypedLogPort.jac_le
#print axioms ColdStartV13.VisitImpulseNativeTypedLogPort.loss_smooth
#print axioms ColdStartV13.VisitImpulseNativeTypedLogPort.derivative
