import ColdStartV13.VisitPositionMixedScore
import ColdStartV13.VisitPositionAugmentedHessian
import ColdStartV13.VisitMixedOperatorCoordinates
import ColdStartV13.VisitExactOUProjectionDerivative

namespace ColdStartV13.VisitShiftedActualScoreJet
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
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "E" => V I
local notation "F" => V K
local notation "S" => E×E

/-- The ordinary position derivative of the actual relative momentum score
times the position-only multiplier, in the same coordinates used by the easy
window estimate. No mixed derivative or derivative of the matrix is an input. -/
theorem actual_shifted_score_product (L : S → ℝ) (hL : ContDiff ℝ 2 L)
    (N : E → F →L[ℝ] E) (hN : Differentiable ℝ N) (q : S) (ki : K×I) :
    (fderiv ℝ (fun y : E => (N y).adjoint (momScore L (y,q.2))) q.1 (std ki.2)) ki.1 =
      acted (coefficient (N q.1))
        (fun j i => fderiv ℝ (fun o => posScore L (q.1,o)) q.2 (std j) i) ki +
      differentiated (fun i => coefficient (fderiv ℝ N q.1 (std i)))
        (fun j => momScore L q j) ki := by
  have hIns : HasFDerivAt (fun y : E => (y,q.2))
      (VisitRelativeScoreSlots.left (M:=E)) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have hm := ((momScore_smooth L hL).differentiable_one q).hasFDerivAt.comp q.1 hIns
  have hn := (starL : (F →L[ℝ] E) →L[ℝ] (E →L[ℝ] F)).hasFDerivAt.comp q.1 (hN q.1).hasFDerivAt
  have hh := (hn.clm_apply hm).fderiv
  change fderiv ℝ (fun y : E => (N y).adjoint (momScore L (y,q.2))) q.1 = _ at hh
  rw [hh]
  change ((N q.1).adjoint (posDeriv (momScore L) q ki.2) +
    (fderiv ℝ N q.1 (std ki.2)).adjoint (momScore L q)) ki.1 = _
  change ((N q.1).adjoint (posDeriv (momScore L) q ki.2)) ki.1 +
    ((fderiv ℝ N q.1 (std ki.2)).adjoint (momScore L q)) ki.1 = _
  have hcoord (j : I) (y : E) : ⟪y,std j⟫_ℝ = y j := by
    rw [std_eq]
    simp [GaussianSobolev.basisDir,EuclideanSpace.inner_single_right]
  have hMixed (j : I) : posDeriv (momScore L) q ki.2 j =
      fderiv ℝ (fun o => posScore L (q.1,o)) q.2 (std j) ki.2 := by
    simpa only [hcoord] using mixed_score_transpose L hL q ki.2 j
  have hA := adjoint_coefficient (N q.1) (fun j => posDeriv (momScore L) q ki.2 j) ki.1
  have hB := adjoint_coefficient (fderiv ℝ N q.1 (std ki.2)) (fun j => momScore L q j) ki.1
  change ((N q.1).adjoint (posDeriv (momScore L) q ki.2)) ki.1 = _ at hA
  change ((fderiv ℝ N q.1 (std ki.2)).adjoint (momScore L q)) ki.1 = _ at hB
  rw [hA,hB]
  simp only [acted,differentiated,hMixed]

omit [DecidableEq I] [DecidableEq K] in
/-- The Gram price of the priced window is bounded by the manuscript's
same H_N quadratic form; the difference is exactly the position Hessian. -/
theorem actual_position_gram_le_augmented (J : E → ℝ) (N : E → F →L[ℝ] E)
    (x w : E) (hJ : 0 ≤ fderiv ℝ (fderiv ℝ J) x w w) :
    (∑ i, inner ℝ ((fderiv ℝ N x (std i)) ((fderiv ℝ N x (std i)).adjoint w)) w)
      ≤ inner ℝ w (hNPos J N x w) := by
  rw [hNPos_form]
  have he (T : F →L[ℝ] E) : inner ℝ (T (T.adjoint w)) w = ‖T.adjoint w‖^2 := by
    rw [← T.adjoint_inner_right,real_inner_self_eq_norm_sq]
  simp only [he]
  linarith

end
end ColdStartV13.VisitShiftedActualScoreJet
#print axioms ColdStartV13.VisitShiftedActualScoreJet.actual_shifted_score_product
#print axioms ColdStartV13.VisitShiftedActualScoreJet.actual_position_gram_le_augmented
