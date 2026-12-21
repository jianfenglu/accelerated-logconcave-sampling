import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ColdStartV13.VisitStackAuxiliaryBPRootLocalEnergy
open ContinuousLinearMap InnerProductSpace Finset
open scoped RealInnerProductSpace BigOperators
noncomputable section
variable {X R L : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
variable {I : Type*} [Fintype I]

/-- Native root + local directions are allowed different Euclidean
dimensions. This is only Cauchy–Schwarz on scalar energy, with no
dimension/cardinality multiplier on either mark. -/
theorem actual (A₀ : X→L[ℝ]R) (A : I→X→L[ℝ]L) (m₀ : R) (m : I→L) (g : X)
    (h : ∀v,inner ℝ g v=inner ℝ m₀ (A₀ v)+∑i,inner ℝ (m i) (A i v)) :
    ‖g‖^2≤(‖A₀‖^2+∑i,‖A i‖^2)*(‖m₀‖^2+∑i,‖m i‖^2) := by
  have e : g=A₀.adjoint m₀+∑i,(A i).adjoint (m i) := by
    apply ext_inner_right ℝ
    intro v
    rw [h,inner_add_left,sum_inner,←A₀.adjoint_inner_left]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>((A i).adjoint_inner_left _ _).symm)
  have hN : ‖g‖≤‖A₀‖*‖m₀‖+∑i,‖A i‖*‖m i‖ := by
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [←adjoint.norm_map A₀]
      exact le_opNorm A₀.adjoint m₀
    · refine (norm_sum_le univ _).trans (sum_le_sum fun i _=>?_)
      rw [←adjoint.norm_map (A i)]
      exact le_opNorm (A i).adjoint (m i)
  let α : Option I→ℝ := fun i=>i.elim ‖A₀‖ (fun j=>‖A j‖)
  let β : Option I→ℝ := fun i=>i.elim ‖m₀‖ (fun j=>‖m j‖)
  have hc := sum_mul_sq_le_sq_mul_sq univ α β
  have hC : (‖A₀‖*‖m₀‖+∑i,‖A i‖*‖m i‖)^2≤
      (‖A₀‖^2+∑i,‖A i‖^2)*(‖m₀‖^2+∑i,‖m i‖^2) := by
    simpa only [Fintype.sum_option,α,β,Option.elim_none,Option.elim_some] using hc
  exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans hC

/-- Sum the two tested score corrections against the same physical
mark bank. The row budget is charged once per direction, not once
per source coordinate or for each conditional coupling. -/
theorem pair (A₀ B₀ : X→L[ℝ]R) (A B : I→X→L[ℝ]L) (m₀ : R) (m : I→L)
    (δ h : X) {Q : ℝ}
    (hδ : ∀v,inner ℝ δ v=inner ℝ m₀ (A₀ v)+∑i,inner ℝ (m i) (A i v))
    (hh : ∀v,inner ℝ h v=inner ℝ m₀ (B₀ v)+∑i,inner ℝ (m i) (B i v))
    (hQ : (‖A₀‖^2+∑i,‖A i‖^2)+(‖B₀‖^2+∑i,‖B i‖^2)≤Q) :
    ‖δ‖^2+‖h‖^2≤Q*(‖m₀‖^2+∑i,‖m i‖^2) := by
  have hM : 0≤‖m₀‖^2+∑i,‖m i‖^2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _=>sq_nonneg ‖m i‖))
  calc
    _ ≤ _ := add_le_add (actual A₀ A m₀ m δ hδ) (actual B₀ B m₀ m h hh)
    _ = ((‖A₀‖^2+∑i,‖A i‖^2)+(‖B₀‖^2+∑i,‖B i‖^2))*(‖m₀‖^2+∑i,‖m i‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hQ hM

end
end ColdStartV13.VisitStackAuxiliaryBPRootLocalEnergy
#print axioms ColdStartV13.VisitStackAuxiliaryBPRootLocalEnergy.actual
#print axioms ColdStartV13.VisitStackAuxiliaryBPRootLocalEnergy.pair
