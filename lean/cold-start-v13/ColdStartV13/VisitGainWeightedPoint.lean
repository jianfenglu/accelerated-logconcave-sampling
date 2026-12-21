import ColdStartV13.VisitGainReadEnvelope
namespace ColdStartV13.VisitGainWeightedPoint
open ColdStartV13.VisitGainReadEnvelope
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 550000
/-- The same raw weighted integrand as in the actual DCT, pointwise, at
the exact moving gain operator and moving columns. -/
theorem point (g : E→ℝ) (k : F→ℝ) (A : E→E→L[ℝ]ℝ) (P : E→E→L[ℝ]E)
    (Q : ℝ→E→L[ℝ]F) (u v : ℝ→E) (t : ℝ) (x : E)
    (hQ : DifferentiableAt ℝ Q t) (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t)
    (hk : Differentiable ℝ k) (hkp : ∀ z,0<k z) (hS : Differentiable ℝ (fderiv ℝ (Real.log ∘ k))) :
    let S := fderiv ℝ (Real.log ∘ k)
    let p := fun s=>g x*k (Q s x)
    let U := fun s=>VisitGainReadEnvelope.read A P S (Q s) (u s) x
    let V := fun s=>VisitGainReadEnvelope.read A P S (Q s) (v s) x
    let dU := readDot A P S (Q t) (deriv Q t) (u t) (deriv u t) x
    let dV := readDot A P S (Q t) (deriv Q t) (v t) (deriv v t) x
    let H := (U t*V t)*S (Q t x) (deriv Q t x) + (dU*V t+U t*dV)
    HasDerivAt (fun s=>p s*(U s*V s)) (p t*H) t := by
  intro S p U V dU dV H
  have hw := hasDeriv A P S Q (deriv Q t) u (deriv u t) t x (hS _) hQ.hasDerivAt hu.hasDerivAt
  have hz := hasDeriv A P S Q (deriv Q t) v (deriv v t) t x (hS _) hQ.hasDerivAt hv.hasDerivAt
  have h1 := hQ.hasDerivAt.clm_apply (hasDerivAt_const t x)
  have hk1 := (hk _).hasFDerivAt.comp_hasDerivAt t h1
  have hlog : fderiv ℝ k (Q t x) (deriv Q t x)/k (Q t x)=S (Q t x) (deriv Q t x) := by
    have he : S (Q t x) = (k (Q t x))⁻¹ • fderiv ℝ k (Q t x) :=
      ((hk _).hasFDerivAt.log (hkp _).ne').fderiv
    rw [he,div_eq_mul_inv]; exact mul_comm _ _
  have hden : HasDerivAt p (p t*S (Q t x) (deriv Q t x)) t := by
    apply (hk1.const_mul (g x)).congr_deriv
    simp only [map_zero,add_zero,p]
    rw [(div_eq_iff (hkp _).ne').mp hlog]; ring
  apply (hden.mul (hw.mul hz)).congr_deriv
  change (p t*S (Q t x) (deriv Q t x))*(U t*V t)+p t*(dU*V t+U t*dV)=_
  dsimp only [H]; ring
end
end ColdStartV13.VisitGainWeightedPoint
#print axioms ColdStartV13.VisitGainWeightedPoint.point
