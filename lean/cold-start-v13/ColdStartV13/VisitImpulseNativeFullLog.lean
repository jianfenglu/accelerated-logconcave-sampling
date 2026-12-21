import ColdStartV13.VisitImpulseNativeDeltaFibre
import ColdStartV13.VisitImpulseScheduledLagMeas
import ColdStartV13.VisitImpulseJointLagContinuity
import ColdStartV13.VisitFullArrayThirdChart
import ColdStartV13.VisitCoefficientPhysicalChart

namespace ColdStartV13.VisitImpulseNativeFullLog
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientPhysicalChart ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitImpulseNativeNonzeroAdjoint
open ColdStartV13.VisitImpulseCompactLagMeas ColdStartV13.VisitImpulseJointLagContinuity
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
abbrev Tape (C : Data d) := ArraySpace (Total C.p C.H+1) d

/-- The full native entropy cutoff test includes the exact local
position-dependent output and its own two-slot determinant. The
ambient Gibbs reference is never replaced by a new Gaussian. -/
def test (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (t : ℝ)
    (x : X) (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (U : Tape C→ℝ) (y : Tape C) : ℝ :=
  let a := center C.frame x i l y
  let w := pair j y
  let Θ := fun z=>phi0 C.frame hr hr₁ t (a,z)
  referencePotential (Θ w)-U y-Real.log (fderiv ℝ Θ w).det

private theorem force_three (C : Data d) (t : ℝ) (ht : 0<t) :
    ContDiff ℝ 3 (C.frame.force t) := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hF : C.frame.force=fun t=>meanForce (gibbs (scaledPotential C.U C.a))
      (scaledPotential C.U C.a) t := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA C.k16 rfl C.cut=hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have ha : 0<C.a := by unfold Data.a; exact Precision.a_pos (by have := C.k16; omega)
  rw [hF]
  exact ClockTableHessian.actual_physical_force_smooth C.hk ha C.hU C.hsc C.hlip C.x₀ C.hmode t ht 3

/-- This is the actual smooth cutoff function with finite physical
precision and the original raw centre. The chart derivative is in
the two output slots, not the Jacobian of another renderer. -/
theorem smooth (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (t : Icc (0:ℝ) 1)
    (x : X) (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (e : Fin (Total C.p C.H+1)→ℝ) :
    ContDiff ℝ 2 (test C hr hr₁ t x i l j (arrayV μ β e)) := by
  let Φ := phi0 C.frame hr hr₁ t
  let R := fun y : Tape C=>(center C.frame x i l y,pair j y)
  let J := fun a : X×B=>(fderiv ℝ Φ a).comp (ContinuousLinearMap.inr ℝ X B)
  have hΦ : ContDiff ℝ 3 Φ :=
    contDiff_snd.sub (correction_contDiff C.frame hr hr₁ t
      (fun s hs _=>force_three C s hs) (by norm_num))
  have hR : ContDiff ℝ 3 R :=
    ((center_smooth C x i l).of_le (by simp)).prodMk
      ((readBlock (noise j).castSucc).contDiff.prodMk (readBlock (active j).castSucc).contDiff)
  have hJ : ContDiff ℝ 2 J :=
    (hΦ.fderiv_right (show (2:ℕ∞ω)+1≤3 by norm_num)).clm_comp contDiff_const
  have hJac (a : X×B) : J a=fderiv ℝ (fun z=>Φ (a.1,z)) a.2 :=
    (VisitImpulseJointLagContinuity.fderiv_right Φ (hΦ.differentiable (by norm_num)) a.1 a.2).symm
  obtain ⟨k,hk,hLip⟩ := scheduled_correction C hr hr₁ t
  have hPos (a : X×B) : 0<(J a).det := by
    rw [hJac]
    obtain ⟨_,_,_,_,h⟩ := VisitImpulseFibreInverse.native_local C.frame hr hr₁ t hLip hk
      (fun s hs _=>scheduled_force_two C s hs) a.1 a.2
    exact h
  have hLog : ContDiff ℝ 2 (fun a=>(Real.log (J a).det)) :=
    ((VisitFullArrayChart.determinant_C2 (S:=B)).comp hJ).log (fun a=>(hPos a).ne')
  have hQ : ContDiff ℝ 2 (ExactLMCMixing.quadratic (E:=X) 1) := by
    have h : ExactLMCMixing.quadratic (E:=X) 1=(fun w : X=>(1/2:ℝ)*inner ℝ w w) := by
      funext w
      unfold ExactLMCMixing.quadratic
      rw [real_inner_self_eq_norm_sq]
    rw [h]
    have hI : ContDiff ℝ 2 (fun w : X=>inner ℝ w w) := contDiff_id.inner ℝ contDiff_id
    exact contDiff_const.mul hI
  have hRef : ContDiff ℝ 2 (referencePotential (E:=X)) :=
    (hQ.comp contDiff_fst).add (hQ.comp contDiff_snd)
  have hTest := ((hRef.comp ((hΦ.of_le (by norm_num : (2:ℕ∞ω)≤3)).comp
    (hR.of_le (by norm_num : (2:ℕ∞ω)≤3)))).sub (actual_C2 μ hβ e)).sub
      (hLog.comp (hR.of_le (by norm_num : (2:ℕ∞ω)≤3)))
  have hEq : test C hr hr₁ t x i l j (arrayV μ β e)=
      fun y=>referencePotential (Φ (R y))-arrayV μ β e y-Real.log (J (R y)).det := by
    funext y
    change referencePotential (Φ (R y))-arrayV μ β e y-
      Real.log (fderiv ℝ (fun z=>Φ ((R y).1,z)) (R y).2).det=_
    rw [←hJac]
  exact hEq.symm ▸ hTest

/-- Freezing the genuine complement gives precisely the diagnostic
used in the lag calculation, on the original full raw log function. -/
theorem fibre_eq (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (t : ℝ)
    (x : X) (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (hj : ((VisitProjectionWeights.physicalWeights C.p C.H).get j).1=nodePath i l)
    (U : Tape C→ℝ) (y : Tape C) :
    let a := center C.frame x i l y
    let Θ := fun z=>phi0 C.frame hr hr₁ t (a,z)
    test C hr hr₁ t x i l j U ∘ fibre j y =
      fun z=>referencePotential (Θ z)-U (fibre j y z)-Real.log (fderiv ℝ Θ z).det := by
  intro a Θ
  funext z
  change referencePotential (phi0 C.frame hr hr₁ t
    (center C.frame x i l (fibre j y z),pair j (fibre j y z))) - U (fibre j y z) -
      Real.log (fderiv ℝ (fun w=>phi0 C.frame hr hr₁ t (center C.frame x i l (fibre j y z),w))
        (pair j (fibre j y z))).det=_
  rw [show center C.frame x i l (fibre j y z)=a from center_const C.frame x i l j hj y _,fibre_pair]

end
end ColdStartV13.VisitImpulseNativeFullLog
#print axioms ColdStartV13.VisitImpulseNativeFullLog.smooth
#print axioms ColdStartV13.VisitImpulseNativeFullLog.fibre_eq
