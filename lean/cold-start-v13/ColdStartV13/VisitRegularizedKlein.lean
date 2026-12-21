import ColdStartV13.VisitMatrixCoordinates
import ColdStartV13.VisitMatrixConditionalEntropy
import Mathlib.LinearAlgebra.Trace

/-! Exact fixed-coordinate matrix Klein tangent and regularization. -/
namespace ColdStartV13.VisitRegularizedKlein

open Finset Real InnerProductSpace MeasureTheory WithLp ContinuousLinearMap
open ColdStartV13.VisitRootDerivative ColdStartV13.VisitMatrixKlein
open ColdStartV13.VisitSpectralContinuity ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitGramGeometry
open scoped RealInnerProductSpace
noncomputable section

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] [Fintype J]

local notation "EndOf" E:max => (E →L[ℝ] E)
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ops" I:max => ((Vec I) →L[ℝ] (Vec I))

def tr (A : EndOf E) : ℝ := LinearMap.trace ℝ E A.toLinearMap

omit [FiniteDimensional ℝ E] in
theorem trace_on_orthonormal (e : OrthonormalBasis I ℝ E) (A : EndOf E) :
    tr A = ∑ i, ⟪e i,A (e i)⟫ := by
  classical
  rw [tr,LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
  simp [Matrix.trace,LinearMap.toMatrix_apply,e.repr_apply_apply]

theorem hs_invariant (e : OrthonormalBasis I ℝ E) (b : OrthonormalBasis J ℝ E)
    (A : EndOf E) : hsSq e A = hsSq b A :=
  (hs_adjoint e b A).symm.trans (hs_adjoint b b A)

theorem entropy_trace (A : EndOf E) (hA : A.IsSymmetric) :
    matrixEntropy A hA = tr (A * spectralMap log A hA) := by
  rw [trace_on_orthonormal (hA.eigenvectorBasis rfl)]
  unfold matrixEntropy
  apply sum_congr rfl
  intro i _
  have he : A (hA.eigenvectorBasis rfl i) =
      hA.eigenvalues rfl i • hA.eigenvectorBasis rfl i := hA.apply_eigenvectorBasis rfl i
  change _ = ⟪hA.eigenvectorBasis rfl i,A (spectralMap log A hA (hA.eigenvectorBasis rfl i))⟫
  unfold spectralMap
  rw [diagonal_eigen,map_smul,he,smul_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,
    (hA.eigenvectorBasis rfl).orthonormal.norm_eq_one,one_pow,mul_one,mul_comm]

def tangent (B : EndOf E) (hB : B.IsSymmetric) : EndOf E :=
  spectralMap (fun x => 1+log x) B hB

theorem tangent_adjoint (B : EndOf E) (hB : B.IsSymmetric) :
    (tangent B hB).adjoint = tangent B hB := diagonal_adjoint _ _

theorem tangent_trace (A B : EndOf E) (hB : B.IsSymmetric) :
    tr (tangent B hB * (A-B)) =
      ∑ j : Fin (Module.finrank ℝ E), (1+log (hB.eigenvalues rfl j))*
        ⟪hB.eigenvectorBasis rfl j,(A-B) (hB.eigenvectorBasis rfl j)⟫ := by
  rw [trace_on_orthonormal (hB.eigenvectorBasis rfl)]
  apply sum_congr rfl
  intro j _
  let b := hB.eigenvectorBasis rfl j
  let T := tangent B hB
  change ⟪b,T ((A-B) b)⟫ = _
  rw [←T.adjoint_inner_left,tangent_adjoint]
  change ⟪spectralDiagonal (hB.eigenvectorBasis rfl) _ b,(A-B) b⟫ = _
  rw [diagonal_eigen,real_inner_smul_left]

theorem tangent_add_id (A : EndOf E) (hA : A.IsSymmetric) :
    tangent A hA = 1+spectralMap log A hA := by
  let b := hA.eigenvectorBasis rfl
  have hh (i : Fin (Module.finrank ℝ E)) :
      tangent A hA (b i) = (1+spectralMap log A hA) (b i) := by
    change spectralDiagonal b _ (b i) = (1+spectralDiagonal b _) (b i)
    rw [add_apply]
    change spectralDiagonal b _ (b i) = b i+spectralDiagonal b _ (b i)
    rw [diagonal_eigen,diagonal_eigen,add_smul,one_smul]
  ext x
  rw [←b.sum_repr x]
  simp only [map_sum,map_smul,hh]

theorem klein_trace_fixed_basis (b : OrthonormalBasis J ℝ E)
    (A B : EndOf E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hAn : ∀ x, 0 ≤ ⟪x,A x⟫) {η : ℝ} (hη : 0 < η)
    (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,B x⟫) :
    hsSq b (spectralRoot A hA-spectralRoot B hB) ≤
      matrixEntropy A hA-matrixEntropy B hB-tr (tangent B hB * (A-B)) := by
  rw [hs_invariant b (hB.eigenvectorBasis rfl),tangent_trace]
  exact spectralRoot_klein A B hA hB hAn (fun _ hx =>
    (mul_pos hη (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (hBg _))

theorem trace_fixed_coordinates (K P : Ops I) :
    tr (K*P) = ∑ ij : I×I, toCoordinates K (ij.1,ij.2)*toCoordinates P (ij.2,ij.1) := by
  classical
  rw [trace_on_orthonormal (EuclideanSpace.basisFun I ℝ),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  change ⟪(EuclideanSpace.basisFun I ℝ) i,K (P ((EuclideanSpace.basisFun I ℝ) i))⟫ = _
  rw [← (EuclideanSpace.basisFun I ℝ).repr_apply_apply,EuclideanSpace.basisFun_repr]
  conv_lhs => rw [←toOperator_toCoordinates K,toOperator_apply]
  rfl

def ridgeEntropy (η : ℝ) (A : Mat I) : ℝ :=
  tr (symmetricPart (addRidge η A)*
    spectralMap log (symmetricPart (addRidge η A)) (symmetricPart_symmetric (addRidge η A)))

def ridgeTangent (η : ℝ) (A : Mat I) : Ops I :=
  tangent (symmetricPart (addRidge η A)) (symmetricPart_symmetric (addRidge η A))

theorem ridgeEntropy_at (η : ℝ) (A : Mat I) (hA : (toOperator A).IsSymmetric) :
    ridgeEntropy η A = matrixEntropy (addRidge η A) (ridge_symmetric η A hA) := by
  unfold ridgeEntropy
  have H (D : Ops I) (hD : D.IsSymmetric) (eq : D=addRidge η A) :
      tr (D*spectralMap log D hD) = matrixEntropy (addRidge η A) (ridge_symmetric η A hA) := by
    subst D
    exact (entropy_trace _ _).symm
  exact H _ _ (symmetricPart_eq _ (ridge_symmetric η A hA))

theorem ridgeTangent_at (η : ℝ) (A : Mat I) (hA : (toOperator A).IsSymmetric) :
    ridgeTangent η A = tangent (addRidge η A) (ridge_symmetric η A hA) := by
  unfold ridgeTangent
  have H (D : Ops I) (hD : D.IsSymmetric) (eq : D=addRidge η A) :
      tangent D hD = tangent (addRidge η A) (ridge_symmetric η A hA) := by
    subst D
    rfl
  exact H _ _ (symmetricPart_eq _ (ridge_symmetric η A hA))

theorem two_mark_klein {η : ℝ} (hη : 0 < η) (A B : Mat I)
    (hA : (toOperator A).IsSymmetric) (hB : (toOperator B).IsSymmetric)
    (hAn : ∀ x, 0 ≤ ⟪x,toOperator A x⟫) (hBn : ∀ x, 0 ≤ ⟪x,toOperator B x⟫) :
    ‖rootCoordinates η A-rootCoordinates η B‖^2 ≤
      ridgeEntropy η A-ridgeEntropy η B-
        ∑ ij : I×I, toCoordinates (ridgeTangent η B) (ij.2,ij.1)*(A (ij.1,ij.2)-B (ij.1,ij.2)) := by
  rw [rootCoordinates_spectral η A hA,rootCoordinates_spectral η B hB,←map_sub,
    coordinates_norm_sq,ridgeEntropy_at η A hA,ridgeEntropy_at η B hB,ridgeTangent_at η B hB]
  have h :=
    klein_trace_fixed_basis (EuclideanSpace.basisFun I ℝ) (addRidge η A) (addRidge η B)
    (ridge_symmetric η A hA) (ridge_symmetric η B hB)
    (fun x => (mul_nonneg hη.le (sq_nonneg _) : 0 ≤ η*‖x‖^2).trans (ridge_gap η A hAn x))
    hη (ridge_gap η B hBn)
  have hDiff : addRidge η A-addRidge η B = toOperator (A-B) := by
    rw [map_sub]
    unfold addRidge
    abel
  rw [hDiff,trace_fixed_coordinates,toCoordinates_toOperator] at h
  refine h.trans_eq ?_
  rw [←Fintype.sum_equiv (Equiv.prodComm I I) _ _ (fun ij => rfl)]
  rfl

end
end ColdStartV13.VisitRegularizedKlein
