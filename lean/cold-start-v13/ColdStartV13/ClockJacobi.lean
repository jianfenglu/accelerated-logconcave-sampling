import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace

/-! Jacobi's formula on finite-dimensional real normed spaces,
with a literal positively oriented logarithmic determinant. -/
namespace ColdStartV13.ClockJacobi
open scoped BigOperators Polynomial
noncomputable section
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem det_differentiable : Differentiable ℝ (fun A : E→L[ℝ] E => A.det) := by
  classical
  let b := Module.finBasis ℝ E
  have hd (A : E→L[ℝ] E) : A.det = (LinearMap.toMatrix b b A.toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [hd, Matrix.det_apply']
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.const_mul
  let f := fun i (A : E→L[ℝ] E) => LinearMap.toMatrix b b A.toLinearMap (σ i) i
  have hf (i : Fin (Module.finrank ℝ E)) : Differentiable ℝ (f i) := by
    let L := (b.coord (σ i)).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ E (b i))
    have he : (L : (E→L[ℝ] E)→ℝ) = f i := by
      funext A
      simp only [f,L,LinearMap.toMatrix_apply,← Module.Basis.coord_apply,ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
      rfl
    exact he ▸ L.differentiable
  have h (s : Finset (Fin (Module.finrank ℝ E))) : Differentiable ℝ (fun A => ∏ i ∈ s, f i A) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hf i).mul ih
  exact h Finset.univ

theorem det_identity_line_derivative (B : E→L[ℝ] E) :
    HasDerivAt (fun t : ℝ => (1+t • B).det) (LinearMap.trace ℝ E B.toLinearMap) 0 := by
  classical
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b B.toLinearMap
  let P := Matrix.det (1+(Polynomial.X : ℝ[X]) • M.map Polynomial.C)
  have he (t : ℝ) : P.eval t = (1+t • B).det := by
    change Polynomial.evalRingHom t (Matrix.det (1+(Polynomial.X : ℝ[X]) • M.map Polynomial.C)) = _
    rw [RingHom.map_det]
    change _ = LinearMap.det ((1+t • B : E→L[ℝ] E).toLinearMap)
    rw [← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,map_add,Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    change (Polynomial.eval t ((1 : Matrix _ _ ℝ[X]) i j)) + t * M i j =
      LinearMap.toMatrix b b ((1+t • B : E→L[ℝ] E).toLinearMap) i j
    rw [show (1+t • B : E→L[ℝ] E).toLinearMap = 1+t • B.toLinearMap from rfl,
      map_add,map_smul,LinearMap.toMatrix_one]
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij, M]
  have he' : P.derivative.eval 0 = LinearMap.trace ℝ E B.toLinearMap := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    exact Matrix.derivative_det_one_add_X_smul M
  simpa only [he',he] using P.hasDerivAt 0

theorem det_line_derivative (A : E ≃L[ℝ] E) (B : E→L[ℝ] E) :
    HasDerivAt (fun t : ℝ => ((A : E→L[ℝ] E)+t • B).det)
      ((A : E→L[ℝ] E).det * LinearMap.trace ℝ E
        (((A.symm : E→L[ℝ] E).comp B).toLinearMap)) 0 := by
  let C := (A.symm : E→L[ℝ] E).comp B
  have he (t : ℝ) : ((A : E→L[ℝ] E)+t • B).det = (A : E→L[ℝ] E).det*(1+t • C).det := by
    have h : (A : E→L[ℝ] E)+t • B = (A : E→L[ℝ] E).comp (1+t • C) := by
      ext x
      change A x + t • B x = A (x + t • A.symm (B x))
      simp
    rw [h]
    exact LinearMap.det_comp _ _
  simpa only [he,C] using ((det_identity_line_derivative C).const_mul (A : E→L[ℝ] E).det)

theorem det_fderiv_apply (A : E≃L[ℝ] E) (B : E→L[ℝ] E) :
    fderiv ℝ (fun A : E→L[ℝ] E => A.det) (A : E→L[ℝ] E) B =
      (A : E→L[ℝ] E).det * LinearMap.trace ℝ E
        (((A.symm : E→L[ℝ] E).comp B).toLinearMap) := by
  have hA : HasDerivAt (fun t : ℝ => (A : E→L[ℝ] E)+t • B) B 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const B).const_add (A : E→L[ℝ] E)
  have h0 : (A : E→L[ℝ] E)+(0:ℝ) • B = (A : E→L[ℝ] E) := by simp
  have h := (h0.symm ▸ (det_differentiable (E:=E) (A : E→L[ℝ] E)).hasFDerivAt).comp_hasDerivAt 0 hA
  simp only [Function.comp_def,zero_smul,add_zero] at h
  exact h.unique (det_line_derivative A B)

theorem logDet_fderiv_apply {A : D→E→L[ℝ] E} {d : D} {dA : D→L[ℝ](E→L[ℝ] E)}
    (hd : HasFDerivAt A dA d) (U : E≃L[ℝ] E) (hU : A d = (U : E→L[ℝ] E))
    (hpos : 0<(A d).det) (v : D) :
    fderiv ℝ (fun d => Real.log (A d).det) d v =
      LinearMap.trace ℝ E (((U.symm : E→L[ℝ] E).comp (dA v)).toLinearMap) := by
  have h := (((Real.hasDerivAt_log hpos.ne').hasFDerivAt).comp d
    (((det_differentiable (E:=E) (A d)).hasFDerivAt).comp d hd))
  change fderiv ℝ (Real.log ∘ (fun A : E→L[ℝ] E => A.det) ∘ A) d v = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  rw [hU,det_fderiv_apply,← hU]
  nth_rewrite 1 [mul_comm]
  rw [← mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul]

end
end ColdStartV13.ClockJacobi
