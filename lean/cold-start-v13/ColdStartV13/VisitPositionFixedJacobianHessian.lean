import ColdStartV13.VisitPositionFixedStackDerivative
import ColdStartV13.VisitWeightedStackInversePosition
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace ColdStartV13.VisitPositionFixedJacobianHessian
open ContinuousLinearMap ColdStartV13.VisitPositionFixedStackChart
open ColdStartV13.VisitPositionFixedStackDerivative
open scoped ContDiff
noncomputable section
variable {X A : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Embedding of the vertical variation into the raw product chart. -/
def verticalPrecomp : ((X×A)→L[ℝ]A)→L[ℝ](A→L[ℝ]A) :=
  (compL ℝ A (X×A) A).flip (inr ℝ X A)

theorem arrayJacobian_full (e : X×A≃X×A) (hp : ∀ y,(e y).1=y.1)
    (he : ContDiff ℝ 1 e) (hi : ContDiff ℝ 1 e.symm) (x : X) (a : A) :
    (arrayJacobian e hp he hi x a).toContinuousLinearMap =
      verticalPrecomp (fderiv ℝ (fun y=>(e y).2) (x,a)) := by
  rw [(arrayJacobian_original e hp he hi x a).1]
  change fderiv ℝ (fun b=>(e (x,b)).2) a =
      (fderiv ℝ (fun y=>(e y).2) (x,a)).comp (inr ℝ X A)
  exact (((he.snd.differentiable one_ne_zero (x,a)).hasFDerivAt).comp a
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) x a)).fderiv

/-- The Hessian of the original array chart is evaluated on the
literal fixed-observation direction (u,∂A u). No extra homogeneous
regularity of Jacobians is assumed. -/
theorem hasFDerivAt_observedJacobian (e : X×A≃X×A) (hp : ∀ y,(e y).1=y.1)
    (he : ContDiff ℝ 2 e) (hi : ContDiff ℝ 1 e.symm) (x : X) (a' : A) :
    let he₁ := he.of_le (show (1:WithTop ℕ∞)≤2 by norm_num)
    let a := input e x a'
    let J := arrayJacobian e hp he₁ hi x a
    let G := -(J.symm.toContinuousLinearMap.comp (fderiv ℝ (fun y=>output e y a) x))
    let D := fderiv ℝ (fderiv ℝ (fun y=>(e y).2)) (x,a)
    HasFDerivAt (fun y=>(arrayJacobian e hp he₁ hi y (input e y a')).toContinuousLinearMap)
      (verticalPrecomp.comp (D.comp ((ContinuousLinearMap.id ℝ X).prod G))) x := by
  intro he₁ a J G D
  let F : X×A→A := fun y=>(e y).2
  let q : X→X×A := fun y=>(y,input e y a')
  have hinput : ContDiff ℝ 1 (fun y=>input e y a') :=
    (hi.comp (contDiff_id.prodMk contDiff_const)).snd
  have hG : HasFDerivAt (fun y=>input e y a') G x := by
    have hh : fderiv ℝ (fun y=>input e y a') x=G :=
      fixed_observation_input_derivative e hp he₁ hi x a'
    rw [←hh]
    exact (hinput.differentiable one_ne_zero x).hasFDerivAt
  have hq : HasFDerivAt q ((ContinuousLinearMap.id ℝ X).prod G) x :=
    (hasFDerivAt_id x).prodMk hG
  have hF : ContDiff ℝ 1 (fderiv ℝ F) :=
    he.snd.fderiv_right (m:=1) (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ F) D (q x) :=
    (hF.differentiable one_ne_zero (q x)).hasFDerivAt
  have h := (verticalPrecomp (X:=X) (A:=A)).hasFDerivAt.comp x (hD.comp x hq)
  have hEq : (fun y=>(arrayJacobian e hp he₁ hi y (input e y a')).toContinuousLinearMap) =
      verticalPrecomp ∘ (fderiv ℝ F ∘ q) := by
    funext y
    exact arrayJacobian_full e hp he₁ hi y (input e y a')
  rwa [hEq]

#print axioms hasFDerivAt_observedJacobian
end
end ColdStartV13.VisitPositionFixedJacobianHessian
