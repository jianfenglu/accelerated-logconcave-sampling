import ColdStartV13.VisitGramGeometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace ColdStartV13.VisitStackTestedHilbertPrice
open Finset ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitGramGeometry
open scoped BigOperators

noncomputable section
variable {E X Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [CompleteSpace Y]

theorem hs_comp_right {I J : Type*} [Fintype I] [Fintype J]
    (e : OrthonormalBasis I ℝ X) (g : OrthonormalBasis J ℝ E)
    (B : E→L[ℝ]Y) (C : X→L[ℝ]E) :
    hsSq e (B.comp C)≤‖C‖^2*hsSq g B := by
  let f := stdOrthonormalBasis ℝ Y
  have h := hs_comp_left f C.adjoint B.adjoint
  rw [←adjoint_comp,hs_adjoint e f,hs_adjoint g f,adjoint.norm_map] at h
  exact h

omit [FiniteDimensional ℝ Y] [CompleteSpace Y] in
/-- Column contractions use the square norm of the actual column, not
its number of labels. This is the finite ℓ² statement for the tested
first and second derivative rows of the stacked observation. -/
theorem tested_column_sum {I : Type*} [Fintype I] (v : I→ℝ) (u : I→Y) :
    ‖∑ i,v i • u i‖^2 ≤ (∑ i,(v i)^2)*(∑ i,‖u i‖^2) := by
  have h := norm_sum_le univ (fun i=>v i • u i)
  simp_rw [norm_smul,Real.norm_eq_abs] at h
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  exact h'.trans (by
    simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun i=>|v i|) (fun i=>‖u i‖))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [FiniteDimensional ℝ Y] [CompleteSpace Y] in
theorem hs_tested_column {I J : Type*} [Fintype I] [Fintype J]
    (e : OrthonormalBasis J ℝ E) (v : I→ℝ) (A : I→E→L[ℝ]Y) :
    hsSq e (∑ i,v i • A i) ≤ (∑ i,(v i)^2)*(∑ i,hsSq e (A i)) := by
  unfold hsSq
  rw [mul_sum]
  simp_rw [_root_.sum_apply,smul_apply]
  calc
    _ ≤ ∑ j, (∑ i,(v i)^2)*(∑ i,‖A i (e j)‖^2) :=
      sum_le_sum (fun j _ => tested_column_sum v (fun i => A i (e j)))
    _ = _ := by rw [←mul_sum,Finset.sum_comm,mul_sum]

/-- A Hessian-tested stack row is differentiated at fixed A′ by the
true partial chart map C. The price is exactly the physical row scale,
the actual gain-column square mass, and the operator norm of C. -/
theorem radius_scaled_position_price {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (e : OrthonormalBasis J ℝ X) (g : OrthonormalBasis K ℝ E)
    (v : I→ℝ) (T : I→E→L[ℝ]Y) (C : X→L[ℝ]E) (r : ℝ) :
    hsSq e (r • ((∑ i,v i • T i).comp C))≤
      r^2*‖C‖^2*(∑ i,(v i)^2)*(∑ i,hsSq g (T i)) := by
  have hScale (L : X→L[ℝ]Y) : hsSq e (r • L)=r^2*hsSq e L := by
    unfold hsSq
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [hScale]
  calc
    _ ≤ r^2*(‖C‖^2*hsSq g (∑ i,v i • T i)) :=
      mul_le_mul_of_nonneg_left (hs_comp_right e g (∑ i,v i • T i) C) (sq_nonneg _)
    _ ≤ r^2*(‖C‖^2*((∑ i,(v i)^2)*(∑ i,hsSq g (T i)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs_tested_column g v T)
        (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

#print axioms radius_scaled_position_price
end
end ColdStartV13.VisitStackTestedHilbertPrice
