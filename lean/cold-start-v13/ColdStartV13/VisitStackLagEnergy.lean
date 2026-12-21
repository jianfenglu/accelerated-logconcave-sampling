import ColdStartV13.VisitStackTestedHilbertPrice
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace ColdStartV13.VisitStackLagEnergy
open ContinuousLinearMap Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {X E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace X] [CompleteSpace E] in
/-- The lag covector is tested on the actual row derivative in the
scaled coordinates. Reciprocal radius appears only on its physical
mark, with no minimum-radius factor on the assembled derivative. -/
theorem test_scaled_mark {I : Type*} [Fintype I] (r : I→ℝ)
    (hr : ∀ i,0<r i) (C : I→X→L[ℝ]E) (m : I→E) (u : X) :
    (∑ i,inner ℝ (m i) (C i u)) = ∑ i,inner ℝ ((r i)⁻¹ • m i) ((r i • C i) u) := by
  apply sum_congr rfl
  intro i _
  rw [smul_apply,real_inner_smul_left,real_inner_smul_right,←mul_assoc,inv_mul_cancel₀ (hr i).ne',one_mul]

/-- Transfer the exact scalar lag differential into an energy price.
The quadratic price uses the finite array of scaled row derivatives,
not a pointwise coordinate bound multiplied by the dimension. -/
theorem lag_energy {I : Type*} [Fintype I] (r : I→ℝ)
    (hr : ∀ i,0<r i) (C : I→X→L[ℝ]E) (m : I→E) (g : X)
    (h : ∀ u, inner ℝ g u=∑ i,inner ℝ (m i) (C i u)) :
    ‖g‖^2≤(∑ i,‖r i • C i‖^2)*(∑ i,‖(r i)⁻¹ • m i‖^2) := by
  let P := fun i=>r i • C i
  let M := fun i=>(r i)⁻¹ • m i
  have he : g=∑ i,(P i).adjoint (M i) := by
    apply ext_inner_right ℝ
    intro u
    rw [h, test_scaled_mark r hr C m]
    rw [sum_inner]
    apply sum_congr rfl
    intro i _
    exact ((P i).adjoint_inner_left _ _).symm
  have hn : ‖g‖≤∑ i,‖P i‖*‖M i‖ := by
    rw [he]
    exact (norm_sum_le univ (fun i=>(P i).adjoint (M i))).trans
      (sum_le_sum fun i _=>by
        rw [←adjoint.norm_map (P i)]
        exact le_opNorm (P i).adjoint (M i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i=>‖P i‖) (fun i=>‖M i‖))

#print axioms lag_energy
end
end ColdStartV13.VisitStackLagEnergy
