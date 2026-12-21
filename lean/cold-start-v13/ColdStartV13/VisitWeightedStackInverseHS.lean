import ColdStartV13.VisitWeightedStackInverseDerivative
import ColdStartV13.VisitGramGeometry

namespace ColdStartV13.VisitWeightedStackInverseHS
open ContinuousLinearMap
open ColdStartV13.VisitWeightedStackInverse ColdStartV13.VisitGramGeometry
noncomputable section
variable {E H X : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "Op" => (E→L[ℝ]E)

def adjointTest (D : X→L[ℝ]Op) (z : E) : X→L[ℝ]E :=
  (ContinuousLinearMap.apply ℝ E z).comp (adjoint.toContinuousLinearMap.comp D)

def inverseTest (J : E≃L[ℝ]E) (D : X→L[ℝ]Op) (z : E) : X→L[ℝ]E :=
  -(J.symm.toContinuousLinearMap.adjoint.comp (adjointTest D (J.symm.toContinuousLinearMap.adjoint z)))

/-- A joint Hilbert–Schmidt price for the derivative of the inverse
transpose. The test is on the original Hessian frame and the proof
does not multiply a directional operator bound by the dimension. -/
theorem inverse_adjoint_hs_weighted {I : Type*} [Fintype I]
    (e : OrthonormalBasis I ℝ X) (J : E≃L[ℝ]E) (B : E→L[ℝ]H)
    (D : X→L[ℝ]Op) {δ L : ℝ} (hsmall : δ*‖B‖<1)
    (hJ : ∀ z,‖(J.toContinuousLinearMap.adjoint-ContinuousLinearMap.id ℝ E) z‖≤δ*‖B z‖)
    (hD : ∀ z,hsSq e (adjointTest D z)≤L^2*‖B z‖^2) (z : E) :
    hsSq e (inverseTest J D z)≤
      ‖J.symm.toContinuousLinearMap‖^2*L^2*(‖B z‖/(1-δ*‖B‖))^2 := by
  let K := J.symm.toContinuousLinearMap.adjoint
  have hK : ‖K‖=‖J.symm.toContinuousLinearMap‖ := adjoint.norm_map _
  have h : hsSq e (K.comp (adjointTest D (K z)))≤‖K‖^2*hsSq e (adjointTest D (K z)) := by
    unfold hsSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [comp_apply,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm _) 2
  have hneg (G : X→L[ℝ]E) : hsSq e (-G)=hsSq e G := by
    simp only [hsSq,neg_apply,norm_neg]
  change hsSq e (-(K.comp (adjointTest D (K z))))≤_
  rw [hneg]
  calc
    _ ≤ ‖K‖^2*hsSq e (adjointTest D (K z)) := h
    _ ≤ ‖K‖^2*(L^2*‖B (K z)‖^2) := mul_le_mul_of_nonneg_left (hD _) (sq_nonneg _)
    _ ≤ ‖K‖^2*(L^2*(‖B z‖/(1-δ*‖B‖))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (inverse_adjoint_weighted J B hsmall hJ z) 2)
        (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by rw [hK,mul_assoc]

#print axioms inverse_adjoint_hs_weighted
end
end ColdStartV13.VisitWeightedStackInverseHS
