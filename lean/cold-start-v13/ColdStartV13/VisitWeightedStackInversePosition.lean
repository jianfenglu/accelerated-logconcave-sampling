import ColdStartV13.VisitWeightedStackInverseHS

namespace ColdStartV13.VisitWeightedStackInversePosition
open ContinuousLinearMap
open ColdStartV13.VisitWeightedStackInverseHS ColdStartV13.VisitGramGeometry
noncomputable section
variable {E H X : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "Op" => (E→L[ℝ]E)

/-- Exact total Fréchet derivative of the inverse-transpose applied to a
fixed tested vector. This is suitable for the fixed-observation X slice. -/
theorem hasFDerivAt_inverse_adjoint_test (J : X→E≃L[ℝ]E)
    {x : X} {D : X→L[ℝ]Op}
    (h : HasFDerivAt (fun s=>(J s).toContinuousLinearMap) D x) (z : E) :
    HasFDerivAt (fun s=>(J s).symm.toContinuousLinearMap.adjoint z) (inverseTest (J x) D z) x := by
  let u := (J x).toUnit
  let K := fun s => (J s).symm.toContinuousLinearMap
  have hFun : Ring.inverse ∘ (fun s=>(J s).toContinuousLinearMap) = K := by
    funext s
    change Ring.inverse (↑(J s).toUnit : Op) = K s
    rw [Ring.inverse_unit]
    rfl
  have hR := (hasFDerivAt_ringInverse (𝕜:=ℝ) u).comp x h
  rw [hFun] at hR
  let L : Op→L[ℝ]E := (ContinuousLinearMap.apply ℝ E z).comp adjoint.toContinuousLinearMap
  have hL := L.hasFDerivAt.comp x hR
  change HasFDerivAt (fun s=>L (K s)) _ x
  convert hL using 1
  · rfl
  · ext v
    change -(K x).adjoint ((D v).adjoint ((K x).adjoint z)) = L (-(K x).comp ((D v).comp (K x)))
    rw [map_neg]
    change -(K x).adjoint ((D v).adjoint ((K x).adjoint z)) =
        -((((K x).comp ((D v).comp (K x))).adjoint) z)
    rw [adjoint_comp,adjoint_comp,comp_apply,comp_apply]

/-- The Hilbert–Schmidt bound is for the actual derivative function,
not merely the matrix expression of a candidate cotangent. -/
theorem fderiv_inverse_adjoint_hs {I : Type*} [Fintype I]
    (e : OrthonormalBasis I ℝ X) (J : X→E≃L[ℝ]E) (B : E→L[ℝ]H)
    {x : X} {D : X→L[ℝ]Op} (h : HasFDerivAt (fun s=>(J s).toContinuousLinearMap) D x)
    {δ L : ℝ} (hsmall : δ*‖B‖<1)
    (hJ : ∀ z,‖((J x).toContinuousLinearMap.adjoint-ContinuousLinearMap.id ℝ E) z‖≤δ*‖B z‖)
    (hD : ∀ z,hsSq e (adjointTest D z)≤L^2*‖B z‖^2) (z : E) :
    hsSq e (fderiv ℝ (fun s=>(J s).symm.toContinuousLinearMap.adjoint z) x)≤
      ‖(J x).symm.toContinuousLinearMap‖^2*L^2*(‖B z‖/(1-δ*‖B‖))^2 := by
  rw [(hasFDerivAt_inverse_adjoint_test J h z).fderiv]
  exact inverse_adjoint_hs_weighted e (J x) B D hsmall hJ hD z

#print axioms hasFDerivAt_inverse_adjoint_test
#print axioms fderiv_inverse_adjoint_hs
end
end ColdStartV13.VisitWeightedStackInversePosition
