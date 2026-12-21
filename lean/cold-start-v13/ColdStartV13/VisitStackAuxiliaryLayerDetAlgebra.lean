import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace ColdStartV13.VisitStackAuxiliaryLayerDetAlgebra
open Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
local notation "End" => Module.End ℝ V

/-- A triangular centre perturbation has determinant one. The earlier
projection consumes no component of the updated layer. Swapping the
two square factors avoids choosing a basis of each branch level. -/
theorem one_add_of_switched_zero (K P : End) (h : P*K=0) :
    (LinearMap.det (1+K*P))=1 := by
  let b := Module.finBasis ℝ V
  let M := LinearMap.toMatrixAlgEquiv b
  have hp : M P*M K=0 := by rw [←map_mul,h,map_zero]
  rw [←LinearMap.det_toMatrix b]
  change (M (1+K*P)).det=_
  rw [map_add,map_one,map_mul,Matrix.det_one_add_mul_comm,hp,add_zero,Matrix.det_one]

/-- Keep the true diagonal Jacobian, not just its sign or a Lipschitz
upper bound. More generally this applies to a split shear whenever
the lower edge term depends only on an unchanged source projection. -/
theorem layer (D Dinv C P : End) (hInv : D*Dinv=1) (hIn : C*P=C)
    (hOut : P*(Dinv*C)=0) :
    (LinearMap.det (D+C))=LinearMap.det D := by
  have h := one_add_of_switched_zero (Dinv*C) P hOut
  have hF : D+C=D*(1+(Dinv*C)*P) := by
    rw [mul_add,mul_one,←mul_assoc,←mul_assoc,hInv,one_mul,hIn]
  rw [hF,map_mul,h,mul_one]
end
end ColdStartV13.VisitStackAuxiliaryLayerDetAlgebra
#print axioms ColdStartV13.VisitStackAuxiliaryLayerDetAlgebra.layer
