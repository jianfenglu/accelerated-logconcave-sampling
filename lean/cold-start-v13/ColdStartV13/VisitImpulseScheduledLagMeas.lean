import ColdStartV13.VisitImpulseCompactLagMeas

namespace ColdStartV13.VisitImpulseCompactLagMeas
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitImpulseCompactLagRead ColdStartV13.VisitImpulseCompactObservedTest
open ColdStartV13.LocalZeroGainBlock ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitImpulseCompactPhysicalCoeff ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitImpulseScheduledFibrePrice
open scoped ENNReal NNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

theorem scheduled_force_two (C : Data d) (t : ℝ) (ht : 0<t) :
    ContDiff ℝ 2 (C.frame.force t) := by
  have hAA : 90≤C.A := by have := C.hA;omega
  have hf : C.frame.force=fun t=>meanForce (gibbs (scaledPotential C.U C.a))
      (scaledPotential C.U C.a) t := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hAA C.k16 rfl C.cut=hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hapos : 0<C.a := by unfold Data.a;exact Precision.a_pos (by have := C.k16;omega)
  rw [hf]
  exact ClockTableHessian.actual_physical_force_smooth C.hk hapos C.hU C.hsc C.hlip C.x₀ C.hmode t ht 2

theorem scheduled_correction (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (u : Icc (0:ℝ) 1) :
    ∃ k : NNReal,k<1 ∧ LipschitzWith k (LocalZeroGainBlock.correction C.frame hr hr₁ u) := by
  have hAA : 90≤C.A := by have := C.hA;omega
  have hs := scheduled hAA C.k16 rfl C.cut C.hk hr hr₁ C.hU C.hsc C.hlip C.x₀ C.hmode
  exact ⟨_,hs.1,hs.2.2 u u.property⟩

theorem scheduled_mark_cont (C : Data d) (u : Icc (0:ℝ) 1)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w)
    (vtx : N C.p h) :
    let β := precisionGain w
    let s := sampleLength (1/16) g₁ g₂
    let ζ := ones (p:=C.p) (h:=h)
    let e := full β (retained C.p (h+1) ζ s)
    let K := select (p:=C.p) (h:=h)
    Continuous (compactMark C.frame g₁ g₂ u x μ β (e ∘ K) vtx) := by
  intro β s ζ e K
  have hr := radius_bounds C.frame.q_pos C.frame.q_ceil vtx.val.2.1 (rayPath vtx.val)
  obtain ⟨k,hk,hLip⟩ := scheduled_correction C hr.1 hr.2 u
  have hβ : β^2<1 := (physical_gain hw).2.2
  exact mark_cont (h:=h) C.frame g₁ g₂ u x μ hβ ζ s vtx hk
    (fun t ht _=>scheduled_force_two C t ht) hLip

set_option maxHeartbeats 500000 in
theorem mark_square_meas {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (r : ℝ) (H : S→(X×X)→L[ℝ]ℝ) (hH : Continuous H) :
    Measurable (fun b : S=>ENNReal.ofReal (‖r⁻¹ •
      (H b).comp (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap‖^2)) := by
  let E : (WithLp 2 (X×X))→L[ℝ](X×X) := (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap
  have hE : Continuous (fun _ : S=>E) := continuous_const
  have hs : Continuous (fun _ : S=>(r⁻¹:ℝ)) := continuous_const
  have hLin : Continuous (fun b : S=>(H b).comp E) := hH.clm_comp hE
  have hScaled : Continuous (fun b : S=>r⁻¹ • (H b).comp E) := hs.smul hLin
  have hNorm : Continuous (fun b : S=>‖r⁻¹ • (H b).comp E‖) := hScaled.norm
  have hSq : Continuous (fun b : S=>‖r⁻¹ • (H b).comp E‖^2) := hNorm.pow 2
  exact hSq.measurable.ennreal_ofReal

/-- The very squared mark requested by CompactObservedTest.lag_test
is measurable on the genuine scheduled clock. No uniform fibre
score estimate or moment is needed for this prerequisite. -/
theorem scheduled_square (C : Data d) (u : Icc (0:ℝ) 1) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) (vtx : N C.p h) :
    let r := radius C.q vtx.val.2.1 (rayPath vtx.val)
    let β := precisionGain w
    let s := sampleLength (1/16) g₁ g₂
    let ζ := ones (p:=C.p) (h:=h)
    let e := full β (retained C.p (h+1) ζ s)
    let K := select (p:=C.p) (h:=h)
    let E := (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap
    Measurable (fun b : ArraySpace (M C.p h) d=>
      ENNReal.ofReal (‖r⁻¹ • (compactMark C.frame g₁ g₂ u x μ β (e ∘ K) vtx b).comp E‖^2)) := by
  intro r β _ _ e K _
  exact mark_square_meas r (compactMark C.frame g₁ g₂ u x μ β (e ∘ K) vtx)
    (scheduled_mark_cont C u μ x g₁ g₂ hw vtx)

end
end ColdStartV13.VisitImpulseCompactLagMeas
#print axioms ColdStartV13.VisitImpulseCompactLagMeas.scheduled_mark_cont
#print axioms ColdStartV13.VisitImpulseCompactLagMeas.mark_square_meas
#print axioms ColdStartV13.VisitImpulseCompactLagMeas.scheduled_square

