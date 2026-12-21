import ColdStartV13.VisitGramGeometry
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace ColdStartV13.VisitStackTriangularEnergy
open ContinuousLinearMap ColdStartV13.VisitGramGeometry
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A common small causal coupling in the actual scaled array
absorbs the stack equation without paying any number of components. -/
theorem absorb_value (L : E→L[ℝ]E) (hL : ‖L‖≤1/2) (w g : E)
    (h : w=g+L w) : ‖w‖≤2*‖g‖ := by
  have hw : ‖w‖≤‖g‖+‖L w‖ := calc
    ‖w‖ = ‖g+L w‖ := congrArg (fun v : E=>‖v‖) h
    _ ≤ _ := norm_add_le _ _
  have hw' := (L.le_opNorm w).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg w))
  linarith only [hw,hw']

/-- The same triangular elimination is valid for the derivative
at a fixed observed tape: use the same true coupling in every
basis direction and sum squared energies only afterwards. -/
theorem absorb_jacobian_hs {J : Type*} [Fintype J] (e : OrthonormalBasis J ℝ X)
    (L : E→L[ℝ]E) (hL : ‖L‖≤1/2) (W G : X→L[ℝ]E)
    (h : W=G+L.comp W) : hsSq e W≤4*hsSq e G := by
  unfold hsSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : W (e i)=G (e i)+L (W (e i)) := DFunLike.congr_fun h _
  exact (pow_le_pow_left₀ (norm_nonneg _) (absorb_value L hL _ _ hi) 2).trans_eq
    (by ring)

#print axioms absorb_jacobian_hs
end
end ColdStartV13.VisitStackTriangularEnergy
