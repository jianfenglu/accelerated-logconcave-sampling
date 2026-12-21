import ColdStartV13.ClockJacobi
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Time derivative of the true Gaussian log-Jacobian defect.
This is pointwise before taking expectation; the trace correction is
not discarded. The mixed derivative is proved by Hessian symmetry. -/
namespace ColdStartV13.ClockDefectDerivative
open ColdStartV13.ClockJacobi
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def fibreJ (T : ℝ×E → E) (z : ℝ×E) : E→L[ℝ] E :=
  fderiv ℝ T z ∘L ContinuousLinearMap.inr ℝ ℝ E

def velocity (T : ℝ×E → E) (z : ℝ×E) : E :=
  fderiv ℝ T z (1,0)

omit [FiniteDimensional ℝ E] in
theorem fibreJ_eq {T : ℝ×E→E} {u : ℝ} {z : E} (h : DifferentiableAt ℝ T (u,z)) :
    fibreJ T (u,z) = fderiv ℝ (fun y => T (u,y)) z := by
  have hi : HasFDerivAt (fun y : E => (u,y)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
    (hasFDerivAt_const (x:=z) u).prodMk (hasFDerivAt_id z)
  exact (h.hasFDerivAt.comp z hi).fderiv.symm

omit [FiniteDimensional ℝ E] in
theorem mixed_derivative {T : ℝ×E→E} {u : ℝ} {z : E} (h : ContDiffAt ℝ 2 T (u,z)) :
    fderiv ℝ (fibreJ T) (u,z) (1,0) =
      fderiv ℝ (fun a => velocity T (u,a)) z := by
  let D := fderiv ℝ (fderiv ℝ T) (u,z)
  have hd : HasFDerivAt (fderiv ℝ T) D (u,z) :=
    ((h.fderiv_right (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  let C := (ContinuousLinearMap.compL ℝ E (ℝ×E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)
  let V := ContinuousLinearMap.apply ℝ E ((1,0):ℝ×E)
  have hJ : HasFDerivAt (fibreJ T) (C.comp D) (u,z) := C.hasFDerivAt.comp (u,z) hd
  have hi : HasFDerivAt (fun y : E => (u,y)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
    (hasFDerivAt_const (x:=z) u).prodMk (hasFDerivAt_id z)
  have hV : HasFDerivAt (fun a => velocity T (u,a)) ((V.comp D).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) z := (V.hasFDerivAt.comp (u,z) hd).comp z hi
  rw [hJ.fderiv,hV.fderiv]
  ext y
  change D (1,0) (0,y) = D (0,y) (1,0)
  exact h.isSymmSndFDerivAt (show minSmoothness ℝ 2 ≤ (2:ℕ∞ω) by simp) _ _

/-- Eq. (lag)'s local canonical defect with x and A held fixed while
the local clock changes. The right side is the reference derivative
minus the divergence of the moving field pulled back by the fibre. -/
theorem logDefect_clock {T : ℝ×E→E} {u : ℝ} {z : E} {V : E→ℝ}
    (h : ContDiffAt ℝ 2 T (u,z)) (hV : DifferentiableAt ℝ V (T (u,z)))
    (U : E≃L[ℝ] E) (he : fibreJ T (u,z) = (U : E→L[ℝ] E))
    (hP : 0<(fibreJ T (u,z)).det) :
    HasDerivAt (fun t => V (T (t,z))-V z-Real.log (fibreJ T (t,z)).det)
      (fderiv ℝ V (T (u,z)) (velocity T (u,z)) -
        LinearMap.trace ℝ E (((U.symm : E→L[ℝ] E).comp
          (fderiv ℝ (fun a => velocity T (u,a)) z)).toLinearMap)) u := by
  let A := fibreJ T
  let X := (u,z)
  have hD : DifferentiableAt ℝ T X := h.differentiableAt (by norm_num)
  let C := (ContinuousLinearMap.compL ℝ E (ℝ×E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have hA : DifferentiableAt ℝ A X := C.differentiableAt.comp X
    ((h.fderiv_right (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).differentiableAt one_ne_zero)
  have hL := logDet_fderiv_apply hA.hasFDerivAt U he hP ((1,0):ℝ×E)
  have hLg : DifferentiableAt ℝ (fun y => Real.log (A y).det) X := by
    change DifferentiableAt ℝ (Real.log ∘ (fun A : E→L[ℝ] E => A.det) ∘ A) X
    exact (Real.differentiableAt_log hP.ne').comp X ((det_differentiable _).comp X hA)
  have hCurve : HasDerivAt (fun t : ℝ => (t,z)) (1,0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u z)
  have hD' := (hV.hasFDerivAt.comp X hD.hasFDerivAt).comp_hasDerivAt u hCurve
  have hLg' := hLg.hasFDerivAt.comp_hasDerivAt u hCurve
  have hh := (hD'.sub_const (V z)).sub hLg'
  simp only [Function.comp_def,ContinuousLinearMap.comp_apply] at hh
  rwa [hL,mixed_derivative h] at hh

end
end ColdStartV13.ClockDefectDerivative
