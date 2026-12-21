import ColdStartV13.VisitRidgeMomentumTest

/-! Exact identification of the row energies with output Frobenius square
and with the Haar-free Hilbert–Schmidt convention in the OU entropy bound. -/
namespace ColdStartV13.VisitRidgeRowEnergy
open MeasureTheory ProbabilityTheory Real Set Finset InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitRidgeMomentumTest
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMatrixTraceBudget ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitMatrixKlein ColdStartV13.VisitRegularizedKlein
open scoped RealInnerProductSpace ContDiff
noncomputable section

variable {I : Type*} [Fintype I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))

theorem ridge_rowSquare_exact (A : Mat I) (hA : isPSDContraction A)
    {η : ℝ} (hη : 0 ≤ η) :
    ‖rootCoordinates η A‖^2 = traceCLM A+η*(Fintype.card I:ℝ) := by
  let R := toOperator (rootCoordinates η A)
  let b := EuclideanSpace.basisFun I ℝ
  have hG := ridge_gram_exact η hη A hA
  change R.adjoint*R = addRidge η A at hG
  have hS (i : I) : ‖R (b i)‖^2 = ⟪b i,addRidge η A (b i)⟫ := by
    rw [←hG,←real_inner_self_eq_norm_sq]
    exact (R.adjoint_inner_right (b i) (R (b i))).symm
  calc
    _ = VisitGramGeometry.hsSq b R := by
      rw [← coordinates_norm_sq,toCoordinates_toOperator]
    _ = tr (addRidge η A) := by
      rw [trace_on_orthonormal b]
      exact sum_congr rfl (fun i _ => hS i)
    _ = _ := by
      rw [traceCLM_apply,trace_on_orthonormal b,trace_on_orthonormal b]
      have he (i : I) : ⟪b i,addRidge η A (b i)⟫ = ⟪b i,toOperator A (b i)⟫+η := by
        change ⟪b i,toOperator A (b i)+η • b i⟫ = _
        rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
          b.orthonormal.norm_eq_one,one_pow,mul_one]
      simp_rw [he]
      simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem mat_rowSquare_eq (A : V I → Mat I) (x : V I) :
    rowSquare (fun k i z => A z (k,i)) x = ‖A x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,rowSquare]

private theorem hs_rowRiesz {J : Type*} [Fintype J] (a : OrthonormalBasis J ℝ (V I))
    (L : V I →L[ℝ] Mat I) :
    (∑ j, ‖L (a j)‖^2) =
      ∑ α : I×I, ‖(toDual ℝ (V I)).symm ((EuclideanSpace.proj α).comp L)‖^2 := by
  let w (α : I×I) := (toDual ℝ (V I)).symm ((EuclideanSpace.proj α).comp L)
  have hw (α : I×I) (x : V I) : ⟪w α,x⟫ = (L x) α := toDual_symm_apply
  calc
    _ = ∑ j, ∑ α : I×I, ⟪a j,w α⟫^2 := by
      apply sum_congr rfl
      intro j _
      rw [EuclideanSpace.real_norm_sq_eq]
      exact sum_congr rfl (fun α _ => congrArg (fun b : ℝ => b^2) ((hw α (a j)).symm.trans (real_inner_comm (a j) (w α))))
    _ = _ := by
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun α _ => a.sum_sq_inner_right (w α))

theorem hsSq_any_basis {J : Type*} [Fintype J] (b : OrthonormalBasis J ℝ (V I))
    (L : V I →L[ℝ] Mat I) :
    (∑ j, ‖L (b j)‖^2) = GaussianHilbertSchmidt.hsSq L :=
  (hs_rowRiesz b L).trans (hs_rowRiesz (stdOrthonormalBasis ℝ (V I)) L).symm

variable [DecidableEq I]
theorem mat_rowDerivSquare_eq (A : V I → Mat I) (x : V I)
    (hA : DifferentiableAt ℝ A x) :
    rowDerivSquare (fun k i z => A z (k,i)) x =
      GaussianHilbertSchmidt.hsSq (fderiv ℝ A x) := by
  let b := EuclideanSpace.basisFun I ℝ
  rw [←hsSq_any_basis b,rowDerivSquare]
  have hE (k i j : I) :
      partialD j (fun z => A z (k,i)) x = (fderiv ℝ A x (b j)) (k,i) := by
    unfold partialD
    change fderiv ℝ ((EuclideanSpace.proj (k,i)) ∘ A) x (basisDir j) = _
    rw [((EuclideanSpace.proj (k,i)).hasFDerivAt.comp x hA.hasFDerivAt).fderiv,
      comp_apply,EuclideanSpace.basisFun_apply]
    rfl
  simp_rw [hE,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  symm
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k _
  exact Finset.sum_comm

end
end ColdStartV13.VisitRidgeRowEnergy
