import ColdStartV13.VisitRootDerivative
import ColdStartV13.VisitOperatorProfile

/-! The actual regularized spectral root in finite Frobenius coordinates. -/

namespace ColdStartV13.VisitMatrixCoordinates

open Finset Real InnerProductSpace MeasureTheory WithLp ContinuousLinearMap
open ColdStartV13.VisitRootDerivative ColdStartV13.VisitMatrixKlein
open ColdStartV13.VisitOperatorProfile ColdStartV13.VisitGramGeometry
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 220000

variable {I : Type*} [Fintype I]
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ops" I:max => ((Vec I) →L[ℝ] (Vec I))

def toOperatorLinear : (Mat I) →ₗ[ℝ] (Ops I) where
  toFun := matrixOperator
  map_add' A B := by
    ext v i
    change ∑ j, (A (i,j)+B (i,j))*v j =
      (∑ j, A (i,j)*v j)+(∑ j, B (i,j)*v j)
    simp_rw [add_mul,sum_add_distrib]
  map_smul' c A := by
    ext v i
    change ∑ j, (c*A (i,j))*v j = c*(∑ j, A (i,j)*v j)
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring

def toOperator : (Mat I) →L[ℝ] (Ops I) :=
  (toOperatorLinear (I := I)).toContinuousLinearMap

theorem toOperator_apply (A : Mat I) (v : Vec I) (i : I) :
    toOperator A v i = ∑ j, A (i,j)*v j := rfl

def toCoordinatesLinear : (Ops I) →ₗ[ℝ] (Mat I) where
  toFun A := toLp 2 (fun ji => A ((EuclideanSpace.basisFun I ℝ) ji.2) ji.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def toCoordinates : (Ops I) →L[ℝ] (Mat I) :=
  (toCoordinatesLinear (I := I)).toContinuousLinearMap

theorem toCoordinates_apply (A : Ops I) (i j : I) :
    toCoordinates A (i,j) = A ((EuclideanSpace.basisFun I ℝ) j) i := rfl

theorem toOperator_toCoordinates (A : Ops I) :
    toOperator (toCoordinates A) = A := by
  ext x i
  rw [toOperator_apply]
  change (∑ j, A ((EuclideanSpace.basisFun I ℝ) j) i * x j) = A x i
  conv_rhs => rw [←(EuclideanSpace.basisFun I ℝ).sum_repr x]
  simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr]
  change (∑ j, A ((EuclideanSpace.basisFun I ℝ) j) i * x j) =
    (EuclideanSpace.proj i) (∑ j, x j • A ((EuclideanSpace.basisFun I ℝ) j))
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  change A ((EuclideanSpace.basisFun I ℝ) j) i * x j = x j * A ((EuclideanSpace.basisFun I ℝ) j) i
  exact mul_comm _ _

theorem toCoordinates_toOperator (A : Mat I) :
    toCoordinates (toOperator A) = A := by
  classical
  ext ij
  rcases ij with ⟨i,j⟩
  rw [toCoordinates_apply,toOperator_apply,EuclideanSpace.basisFun_apply]
  simp [mul_ite]

theorem coordinates_norm_sq (A : Ops I) :
    ‖toCoordinates A‖^2 = hsSq (EuclideanSpace.basisFun I ℝ) A := by
  unfold hsSq
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [toCoordinates_apply,EuclideanSpace.real_norm_sq_eq]

def addRidge (η : ℝ) (A : Mat I) : Ops I :=
  toOperator A + η • (1 : Ops I)

def rootCoordinates (η : ℝ) (A : Mat I) : Mat I :=
  toCoordinates (fullRoot (addRidge η A))

theorem ridge_symmetric (η : ℝ) (A : Mat I)
    (hA : (toOperator A).IsSymmetric) : (addRidge η A).IsSymmetric := by
  intro x y
  change ⟪toOperator A x+η • x,y⟫ = ⟪x,toOperator A y+η • y⟫
  rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  exact congrArg (fun u : ℝ => u+η*⟪x,y⟫) (hA x y)

theorem ridge_gap (η : ℝ) (A : Mat I)
    (hA : ∀ x, 0 ≤ ⟪x,toOperator A x⟫) : ∀ x, η*‖x‖^2 ≤ ⟪x,addRidge η A x⟫ := by
  intro x
  change η*‖x‖^2 ≤ ⟪x,toOperator A x+η • x⟫
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_left (hA x)

theorem rootCoordinates_spectral (η : ℝ) (A : Mat I) (hA : (toOperator A).IsSymmetric) :
    rootCoordinates η A = toCoordinates (spectralRoot (addRidge η A) (ridge_symmetric η A hA)) := by
  rw [rootCoordinates,fullRoot_of_symmetric _ (ridge_symmetric η A hA)]

theorem rootCoordinates_differentiableAt {η : ℝ} (hη : 0 < η) (A : Mat I)
    (hA : (toOperator A).IsSymmetric) (hPSD : ∀ x, 0 ≤ ⟪x,toOperator A x⟫) :
    DifferentiableAt ℝ (rootCoordinates (I := I) η) A := by
  have hr : DifferentiableAt ℝ (fullRoot (E := Vec I)) (addRidge η A) :=
    (fullRoot_hasFDerivAt (addRidge η A) (ridge_symmetric η A hA)
      hη (ridge_gap η A hPSD)).differentiableAt
  have hR : HasFDerivAt (addRidge (I := I) η) (toOperator (I := I)) A :=
    ((toOperator (I := I)).hasFDerivAt (x := A)).add_const (η • (1 : Ops I))
  have hT : DifferentiableAt ℝ ((fullRoot (E := Vec I)) ∘ addRidge (I := I) η) A :=
    hr.comp A hR.differentiableAt
  have hEnc : DifferentiableAt ℝ (toCoordinates (I := I)) (fullRoot (addRidge η A)) :=
    (toCoordinates (I := I)).differentiableAt
  exact DifferentiableAt.comp A hEnc hT

end
end ColdStartV13.VisitMatrixCoordinates
