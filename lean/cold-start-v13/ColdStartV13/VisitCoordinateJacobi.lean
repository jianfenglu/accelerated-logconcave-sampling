import ColdStartV13.VisitFullArrayThirdChart
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
namespace ColdStartV13.VisitCoordinateJacobi
open Set Matrix Polynomial
noncomputable section
set_option maxHeartbeats 450000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem matrix_det_line_id {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) (Matrix.trace A) 0 := by
  let P : Polynomial ℝ := (1 + (X : Polynomial ℝ) • A.map C).det
  have h : HasDerivAt (fun t : ℝ => P.eval t) (Matrix.trace A) 0 := by
    rw [← Matrix.derivative_det_one_add_X_smul A]
    exact P.hasDerivAt 0
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  change (1 + t • A).det = (Polynomial.evalRingHom t) ((1 + (X : Polynomial ℝ) • A.map C).det)
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hj : i=j <;> simp [hj,Matrix.map_apply,Matrix.smul_apply] <;> exact mul_comm _ _

theorem clm_det_line_id (B : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ => (ContinuousLinearMap.id ℝ E + t • B).det)
      (LinearMap.trace ℝ E B.toLinearMap) 0 := by
  classical
  let b := Module.finBasis ℝ E
  let U := LinearMap.toMatrix b b B.toLinearMap
  have h := matrix_det_line_id U
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  change (ContinuousLinearMap.id ℝ E + t • B).toLinearMap.det = _
  rw [← LinearMap.det_toMatrix b]
  congr 1
  change LinearMap.toMatrix b b (LinearMap.id + t • B.toLinearMap) = _
  simp [U,map_add,map_smul]

theorem clm_det_line (A : E ≃L[ℝ] E) (B : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ => (A.toContinuousLinearMap + t • B).det)
      (A.toContinuousLinearMap.det * LinearMap.trace ℝ E (A.symm.toContinuousLinearMap.comp B).toLinearMap) 0 := by
  have h := (clm_det_line_id (A.symm.toContinuousLinearMap.comp B)).const_mul A.toContinuousLinearMap.det
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  have he : A.toContinuousLinearMap + t • B =
      A.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ E+t • A.symm.toContinuousLinearMap.comp B) := by
    ext x
    simp
  change (A.toContinuousLinearMap + t • B).det = _
  rw [he]
  exact LinearMap.det_comp _ _

theorem fderiv_det_eq (A : E ≃L[ℝ] E) (B : E →L[ℝ] E) :
    fderiv ℝ (fun M : E→L[ℝ]E => M.det) A.toContinuousLinearMap B =
      A.toContinuousLinearMap.det * LinearMap.trace ℝ E (A.symm.toContinuousLinearMap.comp B).toLinearMap := by
  have hl : HasDerivAt (fun t : ℝ => A.toContinuousLinearMap + t • B) B 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add A.toContinuousLinearMap
  have h := (ColdStartV13.VisitFullArrayChart.determinant_C2 (S:=E)).differentiable (by norm_num)
  have he : HasFDerivAt (fun M : E →L[ℝ] E => M.det)
      (fderiv ℝ (fun M : E →L[ℝ] E => M.det) A.toContinuousLinearMap)
      ((fun t : ℝ => A.toContinuousLinearMap + t • B) 0) := by
    simpa only [zero_smul,add_zero] using (h A.toContinuousLinearMap).hasFDerivAt
  have hc := he.comp_hasDerivAt (0:ℝ) hl
  exact hc.unique (clm_det_line A B)
end
end ColdStartV13.VisitCoordinateJacobi
#print axioms ColdStartV13.VisitCoordinateJacobi.fderiv_det_eq
