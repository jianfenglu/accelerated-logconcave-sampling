import ColdStartV13.VisitPositionFixedJacobianHessian

namespace ColdStartV13.VisitPositionFixedStackCotangent
open ContinuousLinearMap ColdStartV13.VisitPositionFixedStackChart
open ColdStartV13.VisitPositionFixedJacobianHessian
open ColdStartV13.VisitWeightedStackInversePosition ColdStartV13.VisitWeightedStackInverseHS
open ColdStartV13.VisitGramGeometry
open scoped ContDiff
noncomputable section
variable {X A H : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The continuum analogue of the fixed-(A') fibre extraction for
the inverse transpose at a true tagged chart. Both the original
Hessian test on (J-I) and the Hilbert–Schmidt Hessian test are left
visible as the two source row bounds, not hidden in a differentiability
premise for an independently chosen (J). -/
theorem position_fixed_actual_chart {I : Type*} [Fintype I]
    (f : OrthonormalBasis I ℝ X) (e : X×A≃X×A) (hp : ∀ y,(e y).1=y.1)
    (he : ContDiff ℝ 2 e) (hi : ContDiff ℝ 1 e.symm) (x : X) (a' : A)
    (B : A→L[ℝ]H) {δ L : ℝ} (hsmall : δ*‖B‖<1) :
    let he₁ := he.of_le (show (1:WithTop ℕ∞)≤2 by norm_num)
    let a := input e x a'
    let J := fun y=>arrayJacobian e hp he₁ hi y (input e y a')
    let G := -((J x).symm.toContinuousLinearMap.comp (fderiv ℝ (fun y=>output e y a) x))
    let D := fderiv ℝ (fderiv ℝ (fun y=>(e y).2)) (x,a)
    let C := verticalPrecomp.comp (D.comp ((ContinuousLinearMap.id ℝ X).prod G))
    (∀ z,‖((J x).toContinuousLinearMap.adjoint-ContinuousLinearMap.id ℝ A) z‖≤δ*‖B z‖) →
    (∀ z,hsSq f (adjointTest C z)≤L^2*‖B z‖^2) →
    ∀ z,hsSq f (fderiv ℝ (fun y=>(J y).symm.toContinuousLinearMap.adjoint z) x)≤
      ‖(J x).symm.toContinuousLinearMap‖^2*L^2*(‖B z‖/(1-δ*‖B‖))^2 := by
  intro he₁ a J G D C hJ hD z
  have h : HasFDerivAt (fun y=>(J y).toContinuousLinearMap) C x :=
    hasFDerivAt_observedJacobian e hp he hi x a'
  exact fderiv_inverse_adjoint_hs f J B h hsmall hJ hD z

#print axioms position_fixed_actual_chart
end
end ColdStartV13.VisitPositionFixedStackCotangent
