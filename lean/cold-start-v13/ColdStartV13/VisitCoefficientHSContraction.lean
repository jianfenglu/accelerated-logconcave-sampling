import ColdStartV13.VisitCoefficientPricedTests
import ColdStartV13.VisitCoefficientTwoRows
/-! Projecting the free derivative index uses the operator norm of the
physical insertion, not an ambient dimension. The Q side is a sum over
the original priced columns, not over the coordinate basis by fiat. -/
namespace ColdStartV13.VisitCoefficientHSContraction
open Finset MeasureTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientPricedTests
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
variable {I J P : Type*} [Fintype I] [Fintype J] [Fintype P]

theorem adjoint_hs (A : E→L[ℝ]F) (b : OrthonormalBasis I ℝ E) (c : OrthonormalBasis J ℝ F) :
    (∑ i,‖A (b i)‖^2)=∑ j,‖A.adjoint (c j)‖^2 := by
  calc
    _ = ∑ i,∑ j, (inner ℝ (A (b i)) (c j))^2 :=
      sum_congr rfl (fun i _ => (c.sum_sq_inner_left _).symm)
    _ = ∑ j,∑ i, (inner ℝ (b i) (A.adjoint (c j)))^2 := by
      rw [sum_comm];simp only [A.adjoint_inner_right]
    _ = _ := sum_congr rfl (fun j _ => b.sum_sq_inner_right _)

theorem insertion_bound (L : F→L[ℝ]G) (C : E→L[ℝ]F) (b : OrthonormalBasis I ℝ E)
    (c : OrthonormalBasis J ℝ F) (o : OrthonormalBasis P ℝ G) :
    (∑ i,‖L (C (b i))‖^2) ≤ ‖C‖^2 * ∑ j,‖L (c j)‖^2 := by
  change (∑ i,‖(L.comp C) (b i)‖^2) ≤ _
  rw [adjoint_hs _ b o,adjoint_hs L c o,mul_sum]
  apply sum_le_sum;intro j _
  rw [ContinuousLinearMap.adjoint_comp]
  change ‖C.adjoint (L.adjoint (o j))‖^2 ≤ _
  have h := pow_le_pow_left₀ (norm_nonneg _) (C.adjoint.le_opNorm (L.adjoint (o j))) 2
  simpa only [mul_pow,ContinuousLinearMap.adjoint.norm_map] using h

theorem column_identity (A : F→L[ℝ]G) (C : E→L[ℝ]F) (Q : E→L[ℝ]E)
    (hQ : ∀ v w,inner ℝ (Q v) w=inner ℝ (Q w) v)
    (b : OrthonormalBasis I ℝ E) (o : OrthonormalBasis P ℝ G) :
    (∑ i,‖Q (C.adjoint (A.adjoint (o i)))‖^2) = ∑ k,‖A (C (Q (b k)))‖^2 := by
  calc
    _ = ∑ i,∑ k,(inner ℝ (Q (C.adjoint (A.adjoint (o i)))) (b k))^2 :=
      sum_congr rfl (fun i _ => (b.sum_sq_inner_left _).symm)
    _ = ∑ k,∑ i,(inner ℝ (A (C (Q (b k)))) (o i))^2 := by
      rw [sum_comm];apply sum_congr rfl;intro k _
      apply sum_congr rfl;intro i _
      rw [hQ,C.adjoint_inner_right,A.adjoint_inner_right]
    _ = _ := sum_congr rfl (fun k _ => o.sum_sq_inner_left _)

variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

theorem lift_sq (h : Fin m→ℝ) (x : X) :
    ‖lift h x‖^2 = (∑ j,h j^2)*‖x‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,lift_apply,mul_pow,←mul_sum,sum_mul]

theorem lift_op (h : Fin m→ℝ) : ‖lift (d:=d) h‖^2 ≤ ∑ j,h j^2 := by
  have hm : 0≤∑ j,h j^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hh : ‖lift (d:=d) h‖ ≤ Real.sqrt (∑ j,h j^2) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    have h1 := lift_sq h x
    have h2 := Real.sq_sqrt hm
    have h3 : (Real.sqrt (∑ j,h j^2)*‖x‖)^2=‖lift h x‖^2 := by rw [mul_pow,h2,h1]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp h3.ge
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hm)

theorem actual_Q_row_energy (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (e : Fin m→ℝ) (y : Y) (A : Y→L[ℝ]G) (o : OrthonormalBasis P ℝ G) :
    (∑ i,‖Q μ β (normalizedRead β e y) ((lift e).adjoint (A.adjoint (o i)))‖^2) =
      ∑ k,‖A (lift e (Q μ β (normalizedRead β e y) ((stdOrthonormalBasis ℝ X) k)))‖^2 :=
  column_identity A _ _ (Q_symmetric μ hb _) _ o

end
end ColdStartV13.VisitCoefficientHSContraction
#print axioms ColdStartV13.VisitCoefficientHSContraction.insertion_bound
#print axioms ColdStartV13.VisitCoefficientHSContraction.lift_op
#print axioms ColdStartV13.VisitCoefficientHSContraction.actual_Q_row_energy
