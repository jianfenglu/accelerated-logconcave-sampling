import ColdStartV13.VisitWeightedStackInverse
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace ColdStartV13.VisitWeightedStackInverseDerivative
open ContinuousLinearMap
open ColdStartV13.VisitWeightedStackInverse
noncomputable section
variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "Op" => (E→L[ℝ]E)

/-- On a true differentiable family of invertible Jacobians, the
position derivative of its inverse transpose has the exact Fréchet
inverse tangent, not an independent postulated field. -/
theorem hasDerivAt_adjoint_inverse (J : ℝ→E≃L[ℝ]E) {x : ℝ} {D : Op}
    (h : HasDerivAt (fun s=>(J s).toContinuousLinearMap) D x) :
    HasDerivAt (fun s=>(J s).symm.toContinuousLinearMap.adjoint)
      (-((J x).symm.toContinuousLinearMap.adjoint.comp
        (D.adjoint.comp (J x).symm.toContinuousLinearMap.adjoint))) x := by
  let u := (J x).toUnit
  let K := fun s => (J s).symm.toContinuousLinearMap
  have hK : HasDerivAt K (-((K x).comp (D.comp (K x)))) x := by
    have hR := (hasFDerivAt_ringInverse (𝕜:=ℝ) u).comp_hasDerivAt x h
    have hFun : Ring.inverse ∘ (fun s=>(J s).toContinuousLinearMap) = K := by
      funext s
      change Ring.inverse (↑(J s).toUnit : Op) = K s
      rw [Ring.inverse_unit]
      rfl
    rw [hFun] at hR
    convert hR using 1
    rfl
  let A : Op ≃ₗᵢ[ℝ] Op := adjoint
  have hA := (A.toContinuousLinearMap.hasFDerivAt (x:=K x)).comp_hasDerivAt x hK
  change HasDerivAt (fun s=>A (K s)) (A (-((K x).comp (D.comp (K x))))) x at hA
  rw [map_neg] at hA
  have hA' : HasDerivAt (fun s=>(K s).adjoint)
      (-(adjoint ((K x).comp (D.comp (K x))))) x := by
    exact hA
  rw [adjoint_comp,adjoint_comp] at hA'
  simpa only [comp_assoc,K] using hA' 

/-- Weighted differential price in every real direction: this is the
ordinary derivative of the actual inverse-transpose field. -/
theorem adjoint_inverse_derivative_weighted (J : ℝ→E≃L[ℝ]E) (B : E→L[ℝ]H)
    {x δ L : ℝ} {D : Op} (h : HasDerivAt (fun s=>(J s).toContinuousLinearMap) D x)
    (hsmall : δ*‖B‖<1) (hL : 0≤L)
    (hJ : ∀ z,‖((J x).toContinuousLinearMap.adjoint-ContinuousLinearMap.id ℝ E) z‖≤δ*‖B z‖)
    (hD : ∀ z,‖D.adjoint z‖≤L*‖B z‖) (z : E) :
    ‖deriv (fun s=>(J s).symm.toContinuousLinearMap.adjoint) x z‖≤
      ‖(J x).symm.toContinuousLinearMap‖*L*(‖B z‖/(1-δ*‖B‖)) := by
  rw [(hasDerivAt_adjoint_inverse J h).deriv]
  exact inverse_adjoint_tangent_weighted (J x) B hL hsmall hJ D hD z

#print axioms hasDerivAt_adjoint_inverse
#print axioms adjoint_inverse_derivative_weighted
end
end ColdStartV13.VisitWeightedStackInverseDerivative
