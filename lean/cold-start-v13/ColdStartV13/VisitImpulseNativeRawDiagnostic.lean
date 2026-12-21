import ColdStartV13.VisitImpulseNativeDeltaFibre
import ColdStartV13.VisitImpulseScheduledLagMeas

namespace ColdStartV13.VisitImpulseNativeRawDiagnostic
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeLagBill
open ColdStartV13.VisitImpulseNativeDeltaFibre ColdStartV13.VisitImpulseCompactLagMeas
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- This is the signed entropy diagnostic at the original raw input.
The pulled-back score of the true pair output is exactly p_A+hhat_A,
when tested on any physical output pair velocity. In particular plug
in the separately verified native Δ on the same y. -/
theorem local_test (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hp : 10≤p) (y : ArraySpace (Total C.p C.H+1) d) (δ : B) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let α := center C.frame x i.val l y
    let w := VisitImpulseFullArrayPair.pair j y
    let U := fun z : B=>arrayV μ β e (y+putPair j (z-w))
    let Θ := fun z=>phi0 C.frame hr.1 hr.2 (u i a) (α,z)
    let φ := fun z=>referencePotential (Θ z)-U z-Real.log (fderiv ℝ Θ z).det
    let P := pA μ β e j y
    fderiv ℝ φ w (Ring.inverse (fderiv ℝ Θ w) δ)=P δ+hhatCLM Θ P w δ := by
  intro l hr j β e α w U Θ φ P
  obtain ⟨k,hk,hLip⟩ := scheduled_correction C hr.1 hr.2 (u i a)
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 2 (C.frame.force t) :=
    scheduled_force_two C t ht
  have hU : HasFDerivAt U (referenceCovector w-P) w :=
    pullback_score μ (physical_gain hp).2.2 e j y
  obtain ⟨hΘ,A,hA,_,hpos⟩ := VisitImpulseFibreInverse.native_local C.frame hr.1 hr.2
    (u i a) hLip hk hF α w
  have ha : A.toContinuousLinearMap*A.symm.toContinuousLinearMap=1 := by
    apply ContinuousLinearMap.ext
    intro v
    exact A.apply_symm_apply v
  have hb : A.symm.toContinuousLinearMap*A.toContinuousLinearMap=1 := by
    apply ContinuousLinearMap.ext
    intro v
    exact A.symm_apply_apply v
  let J : (B→L[ℝ]B)ˣ := ⟨A,A.symm,ha,hb⟩
  have hInv : Ring.inverse (fderiv ℝ Θ w)=A.symm.toContinuousLinearMap := by
    rw [←hA,show A.toContinuousLinearMap=(J:B→L[ℝ]B) from rfl,Ring.inverse_unit]
    rfl
  rw [hInv,VisitImpulseNativeLagBill.covector Θ P w δ hΘ.contDiffAt A hA]
  exact VisitImpulseArrayClockPair.tested C.frame hr.1 hr.2 (u i a) hLip hk hF
    α w δ P U hU A hA.symm hpos

end
end ColdStartV13.VisitImpulseNativeRawDiagnostic
#print axioms ColdStartV13.VisitImpulseNativeRawDiagnostic.local_test
