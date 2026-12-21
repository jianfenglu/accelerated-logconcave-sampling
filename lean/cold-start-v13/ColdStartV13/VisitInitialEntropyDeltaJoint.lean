import ColdStartV13.VisitCoefficientInitialBareMotion
import ColdStartV13.VisitFreshPhysicalSplit

namespace ColdStartV13.VisitInitialEntropyDeltaJoint
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitFreshPhysicalSplit ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialLagMarkedEnergy ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientInitialBareMotion ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ComparisonTableBounds
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Joint-in-X and actual root momentum smoothness of the literal
physical defect, needed to use one measurable raw-law test rather
than measurable selections of conditional scores. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (n : ℕ) :
    ContDiff ℝ n (fun y : X×X=>mark C.frame t y.1 y.2 .delta) := by
  have hA : 90≤C.A := by have := C.hA;omega
  have hh := (VisitInitialPhysicalMarks.actual_initial_marked_jets hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode
    ht 0 false (n:=1) (by decide) (by decide)).1
  change ∀ b,ContDiff ℝ ω (VisitInitialPhysicalMarks.read C.frame t b) at hh
  let D := twoBlock (ι:=Fin d)
  have hD : ContDiff ℝ n D := D.contDiff
  have g₀ : ContDiff ℝ n (fun y : X×X=>B C.frame t y.1 y.2-y.2) := by
    have h := ((hh false).of_le (show (n:WithTop ℕ∞)≤ω by simp)).comp hD
    simpa only [D,Function.comp_def,VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd,B] using h
  have g₁ : ContDiff ℝ n (fun y : X×X=>deriv (fun s=>B C.frame s y.1 y.2) t) := by
    have h := ((hh true).of_le (show (n:WithTop ℕ∞)≤ω by simp)).comp hD
    simpa only [D,Function.comp_def,VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd,B] using h
  have hb : ContDiff ℝ n (fun y : X×X=>B C.frame t y.1 y.2) := by
    simpa only [sub_add_cancel] using g₀.add contDiff_snd
  have hρ : 0<Real.sqrt (1-t^2) :=
    Real.sqrt_pos.mpr (by nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  have hforce (r : ℝ) : C.frame.force r=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA C.k16 rfl C.cut = hD'
    rcases hD' with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hf : ContDiff ℝ n (fun y : X×X=>Fout C.frame t y.1 y.2) := by
    apply ContDiff.comp _ (g:=C.frame.force _) (f:=fun y : X×X=>y.1+t • B C.frame t y.1 y.2)
    · exact contDiff_fst.add (hb.const_smul t)
    · rw [hforce]
      exact ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode _ hρ n
  exact g₁.add hf

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyDeltaJoint
