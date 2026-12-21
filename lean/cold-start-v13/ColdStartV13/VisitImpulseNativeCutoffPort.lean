import ColdStartV13.VisitImpulseNativeRawDiagnostic
import ColdStartV13.VisitImpulseNativeFullLog

namespace ColdStartV13.VisitImpulseNativeCutoffPort
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeLagBill
open ColdStartV13.VisitImpulseCompactLagMeas ColdStartV13.VisitImpulseNativeFullLog
open ColdStartV13.VisitImpulseJointLagContinuity
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The derivative of the full cutoff across any supported current is
priced by the original two-slot signed lag covector. In particular
the cutoff does not require any control of the derivative in the
orthogonal complement or a new source-score growth bound. -/
theorem along (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hp : 10≤p) (y : Tape C) (v : B) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let U := arrayV μ β e
    let w := pair j y
    let Θ := fun z=>phi0 C.frame hr.1 hr.2 (u i a) (center C.frame x i.val l y,z)
    let φ := test C hr.1 hr.2 (u i a) x i.val l j U
    let P := pA μ β e j y
    let J := fderiv ℝ Θ w
    fderiv ℝ φ y (putPair j v)=P (J v)+hhatCLM Θ P w (J v) := by
  intro l hr j β e U w Θ φ P J
  have hβ : β^2<1 := (physical_gain hp).2.2
  have hφ : DifferentiableAt ℝ φ y :=
    ((smooth C hr.1 hr.2 (u i a) x i.val l j μ hβ e).differentiable (by norm_num)) y
  rw [VisitImpulseNativeDeltaFibre.put_eq,
    ←(VisitImpulseFullArrayPair.fibre_fderiv (j:=j) hφ v),
    fibre_eq C hr.1 hr.2 (u i a) x i.val l j (slot_at C i a) U y]
  obtain ⟨k,hk,hLip⟩ := scheduled_correction C hr.1 hr.2 (u i a)
  obtain ⟨_,A,hA,_,_⟩ := VisitImpulseFibreInverse.native_local C.frame hr.1 hr.2
    (u i a) hLip hk (fun t ht _=>scheduled_force_two C t ht) (center C.frame x i.val l y) w
  have hUnit : IsUnit J := by
    change IsUnit (fderiv ℝ Θ w)
    rw [←hA]
    exact unit_fibre A
  obtain ⟨E,hE⟩ := hUnit
  have hInv : Ring.inverse J (J v)=v := by
    rw [←hE,Ring.inverse_unit]
    change (((↑(E⁻¹) : B→L[ℝ]B)*(↑E : B→L[ℝ]B))) v=v
    rw [←Units.val_mul,inv_mul_cancel]
    rfl
  have hTest := VisitImpulseNativeRawDiagnostic.local_test C u μ x i a ζ (s:=s) hp y (J v)
  change fderiv ℝ (fun z=>referencePotential (Θ z)-U (fibre j y z)-
    Real.log (fderiv ℝ Θ z).det) w (Ring.inverse J (J v))=P (J v)+hhatCLM Θ P w (J v) at hTest
  rwa [hInv] at hTest

end
end ColdStartV13.VisitImpulseNativeCutoffPort
#print axioms ColdStartV13.VisitImpulseNativeCutoffPort.along
