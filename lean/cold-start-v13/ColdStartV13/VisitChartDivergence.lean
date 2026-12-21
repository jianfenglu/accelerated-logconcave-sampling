import ColdStartV13.VisitCoordinateJacobi
namespace ColdStartV13.VisitChartDivergence
open Set
open ColdStartV13.VisitCoordinateJacobi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 500000

def div (b : E→E) (x : E) := LinearMap.trace ℝ E (fderiv ℝ b x).toLinearMap
def push (C : E≃E) (b : E→E) (y : E) := fderiv ℝ C (C.symm y) (b (C.symm y))
def logdet (f : E→E) (x : E) := Real.log |(fderiv ℝ f x).det|

omit [FiniteDimensional ℝ E] in
theorem pointwise_inverse (C : E≃E) (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm) (x : E) :
    let B := fderiv ℝ C x
    let V := fderiv ℝ C.symm (C x)
    B.comp V = ContinuousLinearMap.id ℝ E ∧ V.comp B = ContinuousLinearMap.id ℝ E := by
  intro B V
  have h₁ : HasFDerivAt (C ∘ C.symm) (B.comp V) (C x) := by
    have h := ((hC (C.symm (C x))).hasFDerivAt.comp (C x) (hi (C x)).hasFDerivAt)
    simpa only [Equiv.symm_apply_apply] using h
  have h₂ : HasFDerivAt (C.symm ∘ C) (V.comp B) x :=
    ((hi (C x)).hasFDerivAt.comp x (hC x).hasFDerivAt)
  rw [show (C ∘ C.symm) = (_root_.id : E→E) from funext C.apply_symm_apply] at h₁
  rw [show (C.symm ∘ C) = (_root_.id : E→E) from funext C.symm_apply_apply] at h₂
  exact ⟨h₁.unique (hasFDerivAt_id _),h₂.unique (hasFDerivAt_id _)⟩

theorem chart_logdet_dir (C : E≃E) (hC : ContDiff ℝ 2 C) (hi : Differentiable ℝ C.symm) (x v : E) :
  fderiv ℝ (logdet C) x v = LinearMap.trace ℝ E
    ((fderiv ℝ C.symm (C x)).comp (fderiv ℝ (fderiv ℝ C) x v)).toLinearMap := by
  let B := fderiv ℝ C x
  let V := fderiv ℝ C.symm (C x)
  obtain ⟨h₁,h₂⟩ := pointwise_inverse C (hC.differentiable (by norm_num)) hi x
  let A := ContinuousLinearEquiv.equivOfInverse' B V h₁ h₂
  have hn : B.det ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hF := (hC.fderiv_right (m:=1) (by norm_num)).differentiable_one x
  have hD := ColdStartV13.VisitFullArrayChart.determinant_C2 (S:=E) |>.differentiable (by norm_num)
  have h := (((hD B).hasFDerivAt.comp x hF.hasFDerivAt).log hn).fderiv
  have he : logdet C = fun u => Real.log ((fderiv ℝ C u).det) := funext (fun y => Real.log_abs _)
  rw [he]
  change fderiv ℝ (fun u => Real.log (((fun M : E→L[ℝ]E => M.det) ∘ fderiv ℝ C) u)) x v = _
  rw [h]
  change B.det⁻¹ * (fderiv ℝ (fun M : E→L[ℝ]E => M.det) A.toContinuousLinearMap (fderiv ℝ (fderiv ℝ C) x v)) = _
  rw [fderiv_det_eq]
  change B.det⁻¹ * (B.det * _) = _
  rw [inv_mul_cancel_left₀ hn]
  rfl

theorem div_push (C : E≃E) (hC : ContDiff ℝ 2 C) (hi : Differentiable ℝ C.symm)
    (b : E→E) (hb : Differentiable ℝ b) (x : E) :
    div (push C b) (C x) = div b x + fderiv ℝ (logdet C) x (b x) := by
  let B := fderiv ℝ C x
  let V := fderiv ℝ C.symm (C x)
  let H := fderiv ℝ (fderiv ℝ C) x
  let Db := fderiv ℝ b x
  obtain ⟨h₁,h₂⟩ := pointwise_inverse C (hC.differentiable (by norm_num)) hi x
  have hB : HasFDerivAt (fun u : E => fderiv ℝ C u (b u))
      (B.comp Db + H.flip (b x)) x :=
    ((hC.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt.clm_apply (hb x).hasFDerivAt
  have hB' : HasFDerivAt (fun u : E => fderiv ℝ C u (b u))
      (B.comp Db + H.flip (b x)) (C.symm (C x)) := by rwa [Equiv.symm_apply_apply]
  have hP := (hB'.comp (C x) (hi (C x)).hasFDerivAt).fderiv
  have hS : H.flip (b x) = H (b x) := by
    ext u
    exact (hC.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  change LinearMap.trace ℝ E (fderiv ℝ ((fun u : E => fderiv ℝ C u (b u)) ∘ C.symm) (C x)).toLinearMap = _
  rw [hP,hS,chart_logdet_dir C hC hi]
  change LinearMap.trace ℝ E (((B.comp Db + H (b x)).comp V).toLinearMap) = _
  rw [ContinuousLinearMap.add_comp]
  change LinearMap.trace ℝ E (((B.comp Db).comp V).toLinearMap + ((H (b x)).comp V).toLinearMap) = _
  rw [map_add]
  congr 1
  · change LinearMap.trace ℝ E (B.toLinearMap.comp (Db.comp V).toLinearMap) = _
    rw [LinearMap.trace_comp_comm']
    have he : (Db.comp V).comp B = Db := by
      ext u
      change Db ((V.comp B) u) = _
      rw [h₂]
      rfl
    exact congrArg (LinearMap.trace ℝ E) (congrArg ContinuousLinearMap.toLinearMap he)
  · exact LinearMap.trace_comp_comm' _ _
end
end ColdStartV13.VisitChartDivergence
#print axioms ColdStartV13.VisitChartDivergence.div_push
