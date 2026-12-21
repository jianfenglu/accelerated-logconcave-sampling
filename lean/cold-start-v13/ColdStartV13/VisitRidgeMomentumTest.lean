import ColdStartV13.VisitMomentumRegression
import ColdStartV13.VisitMomentumPair
import ColdStartV13.VisitSpectralClockBudget

/-! Exact ridge testing identities for the real Appendix B momentum form. -/
namespace ColdStartV13.VisitRidgeMomentumTest

open Real MeasureTheory ProbabilityTheory Finset InnerProductSpace WithLp ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitRootDerivative ColdStartV13.VisitMatrixKlein
open ColdStartV13.VisitRegularizedKlein ColdStartV13.VisitRidgeContinuity ColdStartV13.VisitGramGeometry
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumPair
open scoped RealInnerProductSpace ContDiff
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ops" I:max => ((V I) →L[ℝ] (V I))

omit [DecidableEq I] in
theorem ridge_gram_exact (η : ℝ) (hη : 0 ≤ η) (A : Mat I) (hA : isPSDContraction A) :
    (toOperator (rootCoordinates η A)).adjoint * (toOperator (rootCoordinates η A)) = addRidge η A := by
  rw [rootCoordinates_spectral η A hA.1,toOperator_toCoordinates,spectralRoot_adjoint]
  exact spectralRoot_square _ _ (fun x =>
    (mul_nonneg hη (sq_nonneg _) : 0 ≤ η*‖x‖^2).trans (ridge_gap η A (fun x => (hA.2 x).1) x))

omit [DecidableEq I] in
theorem coord_adjoint_entry (A : Ops I) (i j : I) :
    toCoordinates A.adjoint (i,j) = toCoordinates A (j,i) := by
  let e := EuclideanSpace.basisFun I ℝ
  unfold toCoordinates toCoordinatesLinear
  change A.adjoint (e j) i = A (e i) j
  calc
    _ = ⟪e i,A.adjoint (e j)⟫ := (e.repr_apply_apply _ _)
    _ = ⟪A.adjoint (e j),e i⟫ := real_inner_comm _ _
    _ = ⟪e j,A (e i)⟫ := A.adjoint_inner_left (e i) (e j)
    _ = _ := (e.repr_apply_apply _ _).symm

omit [DecidableEq I] in
theorem coord_mul_entry (A B : Ops I) (i j : I) :
    toCoordinates (A*B) (i,j) = ∑ k, toCoordinates A (i,k)*toCoordinates B (k,j) := by
  change A (B ((EuclideanSpace.basisFun I ℝ) j)) i = _
  conv_lhs => rw [←toOperator_toCoordinates A,toOperator_apply]
  rfl

theorem momentumQTest_eq_pair_gram (W : V I → ℝ) (R : V I → Mat I) (x : V I) :
    momentumQTest W (fun k i z => R z (k,i)) x =
      momentumPair W x (toCoordinates ((toOperator (R x)).adjoint*toOperator (R x))) := by
  unfold momentumQTest momentumPair
  rw [Fintype.sum_prod_type]
  simp_rw [coord_mul_entry,coord_adjoint_entry,toCoordinates_toOperator,mul_sum]
  calc
    _ = ∑ i:I, ∑ k:I, ∑ j:I, R x (k,i)*(qEntry W i j x*R x (k,j)) :=
      Finset.sum_comm
    _ = ∑ i:I, ∑ j:I, ∑ k:I, R x (k,i)*(qEntry W i j x*R x (k,j)) := by
      exact sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i:I, ∑ j:I, ∑ k:I, qEntry W i j x*(R x (k,j)*R x (k,i)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := Finset.sum_comm

theorem root_test_pair_exact (W : V I → ℝ) (f : V I → Mat I) (x : V I)
    {η : ℝ} (hη : 0 ≤ η) (hA : isPSDContraction (f x)) :
    momentumQTest W (fun k i z => rootCoordinates η (f z) (k,i)) x =
      momentumPair W x (toCoordinates (addRidge η (f x))) := by
  rw [momentumQTest_eq_pair_gram]
  rw [ridge_gram_exact η hη (f x) hA]

theorem ridge_pair_shift (W : V I → ℝ) (x : V I) (A : Mat I) (η : ℝ) :
    momentumPair W x (toCoordinates (addRidge η A)) =
      momentumPair W x A+η*tr (toOperator (qCoordinates W x)) := by
  rw [momentumPair_trace,momentumPair_trace,toOperator_toCoordinates]
  unfold addRidge
  have h : toOperator (qCoordinates W x) * (η • (1 : Ops I)) = η • toOperator (qCoordinates W x) := by
    apply ContinuousLinearMap.ext
    intro y
    change toOperator (qCoordinates W x) (η • y) = η • toOperator (qCoordinates W x) y
    exact map_smul _ _ _
  rw [mul_add,h]
  unfold tr
  change LinearMap.trace ℝ (V I) ((toOperator (qCoordinates W x)*toOperator A).toLinearMap+
    η • (toOperator (qCoordinates W x)).toLinearMap) = _
  rw [map_add,map_smul,smul_eq_mul]

theorem actual_ridge_removal_pointwise (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {c p η : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) (hη : 0 ≤ η)
    (A : Mat I) (x : V I) :
    let W := physicalMomentumPotential μ c p
    momentumPair W x A ≤ momentumPair W x (toCoordinates (addRidge η A))+
      η*(2*p)*(Fintype.card I:ℝ) := by
  dsimp only
  let W := physicalMomentumPotential μ c p
  let Q := toOperator (qCoordinates W x)
  let e := EuclideanSpace.basisFun I ℝ
  have hB (i : I) : -(2*p) ≤ ⟪e i,Q (e i)⟫ := by
    have h := physical_momentum_Q_lower μ hc₀ hc₁ hp x (e i)
    rw [e.orthonormal.norm_eq_one,one_pow,mul_one] at h
    exact h
  have hTrace : -(2*p)*(Fintype.card I:ℝ) ≤ tr Q := by
    rw [trace_on_orthonormal e]
    have h := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => hB i)
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using h
  have hi := mul_le_mul_of_nonneg_left hTrace hη
  change momentumPair W x A ≤ momentumPair W x (toCoordinates (addRidge η A))+
      η*(2*p)*(Fintype.card I:ℝ)
  rw [ridge_pair_shift]
  change _ ≤ momentumPair W x A+η*tr Q+_
  linarith

end
end ColdStartV13.VisitRidgeMomentumTest
