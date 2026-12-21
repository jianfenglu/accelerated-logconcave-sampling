import ColdStartV13.VisitPositionMixedScore
import ColdStartV13.VisitPositionAugmentedHessian
import ColdStartV13.VisitMixedOperatorCoordinates
import ColdStartV13.VisitShiftedMomentumScore

namespace ColdStartV13.VisitJointDensityMomentum
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore ColdStartV13.VisitMixedOperatorCoordinates
open ColdStartV13.VisitPositionBesselMark (posDir posDeriv)
open ColdStartV13.VisitActualMatrixAdjoint (std std_eq)
open ColdStartV13.VisitPositionAugmentedHessian (hNPos hNPos_form)
open ColdStartV13.VisitEasyMixedTerm (acted differentiated)
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget
open ColdStartV13.OUIntegratedMark ColdStartV13.HeatMarkCoupling
open private starL from ColdStartV13.VisitActualGramField
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
local notation "E" => V I
local notation "F" => V K
local notation "S" => E×E

/-- Multiplying the joint density by any retained normalization has
zero momentum derivative: the actual joint score agrees with the
normalized conditional Gibbs score used by the projection theorem. -/
theorem conditional_high_momentum (P : E → E → ℝ) (C : E → ℝ)
    (x o : E) (hP : Differentiable ℝ (P x)) :
    gradient (fun y : E => C x + ((1/2:ℝ)*‖y‖^2-P x y)) o = o-gradient (P x) o := by
  apply ext_inner_right ℝ
  intro e
  rw [inner_gradient_left,inner_sub_left,inner_gradient_left]
  have h := ((((hasFDerivAt_id o).norm_sq.const_mul (1/2:ℝ)).sub (hP o).hasFDerivAt).const_add (C x)).fderiv
  change fderiv ℝ (fun y : E => C x+((1/2:ℝ)*‖y‖^2-P x y)) o = _ at h
  rw [h]
  simp only [sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,id_eq,innerSL_apply_apply,smul_eq_mul]
  ring

theorem conditional_low_momentum (κ : Kernel E E) [IsMarkovKernel κ]
    (C : E → ℝ) (x o : E) {t : ℝ} (ht : 0 < t) :
    let G := fun y : E => (1/2:ℝ)*‖y‖^2+
      Real.log (HeatEquation.density (κ x) (clock t) (Real.exp t • y))
    gradient (fun y : E => C x + G y) o =
      o+Real.exp t • HeatNoiseScore.logDensityScore (κ x) (clock t) (Real.exp t • o) := by
  intro G
  have he : gradient (fun y => C x + G y) o = gradient G o := by
    unfold gradient
    rw [fderiv_const_add]
  rw [he]
  exact VisitShiftedMomentumScore.relative_ou_log_gradient (κ x) ht o

end
end ColdStartV13.VisitJointDensityMomentum
#print axioms ColdStartV13.VisitJointDensityMomentum.conditional_high_momentum
#print axioms ColdStartV13.VisitJointDensityMomentum.conditional_low_momentum
