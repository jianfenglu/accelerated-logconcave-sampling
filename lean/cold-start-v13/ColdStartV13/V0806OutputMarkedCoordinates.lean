import ColdStartV13.V0806SignedLocalField
import ColdStartV13.VisitStackAuxiliaryBPActualRowView
import ColdStartV13.VisitStackAuxiliaryPaidCoordinates
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0806OutputMarkedCoordinates
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.VisitStackAuxiliaryPaidCoordinates (coordinate sum_sq testDirection)
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.VisitStackActualGainLag (pairMark)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (rowVec rowScalar)
open ColdStartV13.VisitStackAuxiliaryBPActualRowView (localView)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitCoefficientLocalPiolaLift (direction)
open ColdStartV13.ImplicitRowBlockLift (projectBlock_basis)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitLocalLagTableEnergy (gain)
open scoped BigOperators ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×(X×X)
local notation "S" C:max => State d (M (Data.p C) h)

private theorem direction_eq (r : ℝ) (k : Option Bool×Fin d) :
    direction r (basisDir k)=testDirection r k := by
  rcases k with ⟨_|b,k⟩
  · simp [direction,VisitCoefficientPairPiola.R,testDirection,projectBlock_basis]
  · cases b <;> simp [direction,VisitCoefficientPairPiola.R,testDirection,projectBlock_basis]

/-- The already verified coefficient-row vector is *exactly* the three
radius-paid components of the physical covector, at every actual input. -/
theorem row (C : Data d) {r : ℝ} (hr : r≠0) (term : Bool) (θ : X→(X×X)≃ᵐ(X×X))
    (a : Y) (Q : X×X→L[ℝ]ℝ) :
    let m := pairMark (gibbs (scaledPotential C.U C.a)) r (gain term C.q) 0 θ a Q
    ∑b : Option Bool,‖pairPaid r m b‖^2=‖rowVec C r term θ a Q‖^2 := by
  intro m
  calc
    _ = ∑k : Option Bool×Fin d,(m (testDirection r k))^2 := (sum_sq hr m).symm
    _ = ∑k : Option Bool×Fin d,((rowVec C r term θ a Q) k)^2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [←direction_eq r k]
      rfl
    _ = _ := (EuclideanSpace.real_norm_sq_eq _).symm

theorem actual (C : Data d) (w : N C.p h) (g₁ g₂ : ℝ) (term : Bool)
    (E : S C≃S C) (θ : X→(X×X)≃ᵐ(X×X)) (f : S C→ℝ) (x : S C) :
    V0806SignedLocalObserved.cost C w g₁ g₂ (gain term C.q) 0 E θ f (E x)=
      ENNReal.ofReal (‖localView C w g₁ g₂ E θ term f (pack (E x))‖^2) := by
  rw [VisitStackAuxiliaryBPActualRowView.at_chart]
  unfold V0806SignedLocalObserved.cost
  rw [E.symm_apply_apply]
  exact congrArg ENNReal.ofReal (row C (radius_bounds C.frame.q_pos C.frame.q_ceil w.val.2.1 (rayPath w.val)).1.ne' term θ _ _)
end
end ColdStartV13.V0806OutputMarkedCoordinates
#assert_standard_axioms ColdStartV13.V0806OutputMarkedCoordinates.actual
#print axioms ColdStartV13.V0806OutputMarkedCoordinates.actual
