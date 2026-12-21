import ColdStartV13.VisitChartDivergence
namespace ColdStartV13.VisitChartContinuity
open Set
open ColdStartV13.VisitChartDivergence
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 550000
omit [FiniteDimensional ℝ E] in
theorem det_inverse {C : E≃E} (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm) (x : E) :
    (fderiv ℝ C x).det ≠ 0 ∧ (fderiv ℝ C.symm (C x)).det = (fderiv ℝ C x).det⁻¹ := by
  obtain ⟨h₁,h₂⟩ := pointwise_inverse C hC hi x
  let B := fderiv ℝ C x
  let V := fderiv ℝ C.symm (C x)
  let A := ContinuousLinearEquiv.equivOfInverse' B V h₁ h₂
  exact ⟨A.toLinearEquiv.isUnit_det'.ne_zero,LinearEquiv.det_coe_symm A.toLinearEquiv⟩
theorem logdet_diff {C : E≃E} (hC : ContDiff ℝ 2 C) (hi : Differentiable ℝ C.symm) :
    Differentiable ℝ (logdet C) := by
  let B := fderiv ℝ C
  have hf : Differentiable ℝ (fun x => (B x).det) :=
    (ColdStartV13.VisitFullArrayChart.determinant_C2 (S:=E) |>.differentiable (by norm_num)).comp
      ((hC.fderiv_right (m:=1) (by norm_num)).differentiable_one)
  have eq : logdet C = fun x => Real.log ((B x).det) := funext (fun x => Real.log_abs _)
  rw [eq]
  exact hf.log (fun x => (det_inverse (hC.differentiable (by norm_num)) hi x).1)

def obs (C : E≃E) (p : E→ℝ) (y : E) := |(fderiv ℝ C.symm y).det| * p (C.symm y)
omit [FiniteDimensional ℝ E] in
theorem log_pull {C : E≃E} (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm)
    (p : E→ℝ) (hp : ∀ x,p x ≠ 0) :
    (Real.log ∘ obs C p) ∘ C = fun x => Real.log (p x)- logdet C x := by
  funext x
  obtain ⟨hn,hD⟩ := det_inverse hC hi x
  change Real.log (|(fderiv ℝ C.symm (C x)).det| * p (C.symm (C x))) = _
  rw [Equiv.symm_apply_apply,hD,Real.log_mul (abs_ne_zero.mpr (inv_ne_zero hn)) (hp _),Real.log_abs,Real.log_inv]
  simp only [logdet,Real.log_abs]
  ring

theorem continuity_push (C : E≃E) (hC : ContDiff ℝ 2 C) (hi : ContDiff ℝ 2 C.symm)
    (b : E→E) (hb : Differentiable ℝ b) (p : E→ℝ) (hp : Differentiable ℝ p) (hpos : ∀ z,0<p z) (x : E) :
    div (push C b) (C x) + fderiv ℝ (Real.log ∘ obs C p) (C x) (push C b (C x)) =
    div b x + fderiv ℝ (Real.log ∘ p) x (b x) := by
  have hCd := hC.differentiable (by norm_num)
  have hid := hi.differentiable (by norm_num)
  have he := log_pull hCd hid p (fun z => (hpos z).ne')
  have ho : (Real.log ∘ obs C p) = fun y => Real.log (p (C.symm y)) - logdet C (C.symm y) := by
    funext y
    have h := congrFun he (C.symm y)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h
  have hL := hp.log (fun y => (hpos y).ne')
  have hJ := logdet_diff hC hid
  have hoD : Differentiable ℝ (Real.log ∘ obs C p) := ho ▸ (hL.comp hid).sub (hJ.comp hid)
  have h := congrArg (fun f : E→ℝ => fderiv ℝ f x (b x)) he
  rw [show fderiv ℝ ((Real.log ∘ obs C p) ∘ C) x =
    (fderiv ℝ (Real.log ∘ obs C p) (C x)).comp (fderiv ℝ C x) from fderiv_comp _ (hoD _) (hCd _),
    show fderiv ℝ (fun u => Real.log (p u)-logdet C u) x =
    fderiv ℝ (Real.log ∘ p) x - fderiv ℝ (logdet C) x from ((hL x).hasFDerivAt.sub (hJ x).hasFDerivAt).fderiv] at h
  simp only [ContinuousLinearMap.comp_apply,sub_apply] at h
  rw [div_push C hC hid b hb]
  change _ + fderiv ℝ (Real.log ∘ obs C p) (C x) (fderiv ℝ C (C.symm (C x)) (b (C.symm (C x)))) = _
  rw [Equiv.symm_apply_apply]
  linarith
/-- If p_t is the actual changing density and its velocity solves the raw strong
continuity equation, then its genuine Jacobian-adjusted density after a fixed
C² diffeomorphism satisfies the observed strong continuity equation with its
specified pushed velocity. This holds pointwise even for nonlinear A′ charts. -/
theorem strong_continuity_in_observed_coordinates (C : E≃E) (hC : ContDiff ℝ 2 C) (hi : ContDiff ℝ 2 C.symm)
    (b : E→E) (hb : Differentiable ℝ b) (p : ℝ→E→ℝ) (t : ℝ)
    (hp : Differentiable ℝ (p t)) (hpos : ∀ s z,0<p s z)
    (hRaw : ∀ z, HasDerivAt (fun s => Real.log (p s z))
      (-div b z - fderiv ℝ (Real.log ∘ p t) z (b z)) t) (y : E) :
    HasDerivAt (fun s => Real.log (obs C (p s) y))
      (-div (push C b) y - fderiv ℝ (Real.log ∘ obs C (p t)) y (push C b y)) t := by
  let x := C.symm y
  have hx : C x = y := C.apply_symm_apply y
  have hn := (det_inverse (C:=C.symm) (hi.differentiable (by norm_num)) (hC.differentiable (by norm_num)) y).1
  have h := (hRaw x).const_add (Real.log |(fderiv ℝ C.symm y).det|)
  have he := continuity_push C hC hi b hb (p t) hp (hpos t) x
  rw [hx] at he
  have heq : -div b x - fderiv ℝ (Real.log ∘ p t) x (b x) =
      -div (push C b) y - fderiv ℝ (Real.log ∘ obs C (p t)) y (push C b y) := by linarith
  rw [← heq]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s =>
    Real.log_mul (abs_ne_zero.mpr hn) (hpos s x).ne'))
end
end ColdStartV13.VisitChartContinuity
#print axioms ColdStartV13.VisitChartContinuity.strong_continuity_in_observed_coordinates
