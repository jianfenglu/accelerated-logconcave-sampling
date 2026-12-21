import ColdStartV13.VisitStackPaidRiesz
import ColdStartV13.VisitArrayConditioning
import ColdStartV13.GaussianSobolev

namespace ColdStartV13.VisitStackAuxiliaryPaidCoordinates
open Finset ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitStackPaidRiesz
open ColdStartV13.GaussianSobolev (V basisDir)
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Y" => X×(X×X)

def testDirection (r : ℝ) (k : Option Bool×Fin d) : Y :=
  match k.1 with
  | none => (basisDir k.2,0)
  | some false => (0,(r⁻¹ • basisDir k.2,0))
  | some true => (0,(0,r⁻¹ • basisDir k.2))

theorem coordinate {r : ℝ} (hr : r≠0) (g : Y→L[ℝ]ℝ) (k : Option Bool×Fin d) :
    g (testDirection r k)=pairPaid r g k.1 k.2 := by
  rcases k with ⟨_|b,k⟩
  · simpa [testDirection,pairCoord,basisDir,EuclideanSpace.inner_single_right] using
      (pair_test hr g (testDirection r ((none : Option Bool),k))).symm
  · have h (e : X) : r • (r⁻¹ • e)=e := by rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
    cases b
    · simpa [testDirection,pairCoord,basisDir,EuclideanSpace.inner_single_right,h] using
        (pair_test hr g (testDirection r ((some false : Option Bool),k))).symm
    · simpa [testDirection,pairCoord,basisDir,EuclideanSpace.inner_single_right,h] using
        (pair_test hr g (testDirection r ((some true : Option Bool),k))).symm

theorem sum_sq {r : ℝ} (hr : r≠0) (g : Y→L[ℝ]ℝ) :
    (∑ k : Option Bool×Fin d,(g (testDirection r k))^2)=
      ∑ b : Option Bool,‖pairPaid r g b‖^2 := by
  classical
  simp_rw [coordinate hr g]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _=>(EuclideanSpace.real_norm_sq_eq (pairPaid r g b)).symm
end
end ColdStartV13.VisitStackAuxiliaryPaidCoordinates
#print axioms ColdStartV13.VisitStackAuxiliaryPaidCoordinates.coordinate
#print axioms ColdStartV13.VisitStackAuxiliaryPaidCoordinates.sum_sq
