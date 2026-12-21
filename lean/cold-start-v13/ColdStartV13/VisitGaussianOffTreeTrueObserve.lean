import ColdStartV13.VisitCoefficientTrueVelocityStripe
namespace ColdStartV13.VisitGaussianOffTreeTrueObserve
open Set Filter MeasureTheory Real
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor
open ColdStartV13.VisitFreshSignedEndpoint ColdStartV13.VisitCoefficientNativePortEnd
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "Z"=>E×E

/-- Exact original arbitrary-speed derivative of the true clock ports. -/
theorem actual (φ:E≃E) (hφ:ContDiff ℝ 1 φ) (hφi:ContDiff ℝ 1 φ.symm)
    (K:E→E→E) (H:E→E) (δ:ℝ) (Ψ:ℝ→Z→Z) (u:ℝ) (hu:u∈unit)
    (hΨ:∀t∈unit,∀z,HasDerivAt (fun s=>Ψ s z)
      (let y:=Ψ t z;δ • (-(fderiv ℝ φ.symm (φ y.1) (K y.1 y.2)),H y.1)) t)
    (z:Z) {r ψ:ℝ} (hr:0<r) (hψ:0<ψ) (du dθ F₀ F₁:E)
    (b term:Bool):
    let y:=Ψ u z
    let V:Z:=δ • (-fderiv ℝ φ.symm (φ y.1) (K y.1 y.2),H y.1)
    du=r⁻¹ • (V.1-fderiv ℝ φ y.1 V.1)→dθ=ψ • K y.1 y.2→F₀-F₁=H y.1→
    (if b then δ • (F₀-F₁) else (if term then 0 else r • du)-(δ/ψ) • dθ)=
      fderiv ℝ (read φ b term) y V := by
  intro y V dU dS hF
  have dv: fderiv ℝ φ y.1 V.1= -δ • K y.1 y.2:=by
    have HH:=VisitGaussianLiteralClockCancel.derivative_cancel φ hφ hφi K H δ Ψ hΨ z u hu
    have hd:HasDerivAt (fun t=>φ (Ψ t z).1) (fderiv ℝ φ y.1 V.1) u:=by
      simpa only [Function.comp_def] using ((hφ.differentiable (by norm_num) y.1).hasFDerivAt.comp_hasDerivAt u (hΨ u hu z).fst)
    exact hd.unique HH
  have pV:(δ/ψ) • dθ=δ • K y.1 y.2:=by rw [dS,smul_smul,div_mul_cancel₀ _ hψ.ne']
  have pU:r • du=V.1-fderiv ℝ φ y.1 V.1:=by rw [dU,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have dW:fderiv ℝ (read φ false false) y V=V.1:=by
    change fderiv ℝ Prod.fst y V=V.1
    have eq:fderiv ℝ (Prod.fst:Z→E) y=ContinuousLinearMap.fst ℝ E E:=fderiv_fst
    exact congrArg (fun h:Z→L[ℝ]E=>h V) eq
  have dW₁:fderiv ℝ (read φ false true) y V=fderiv ℝ φ y.1 V.1:=by
    change fderiv ℝ ((φ:E→E) ∘ Prod.fst) y V=_
    rw [fderiv_comp y (hφ.differentiable (by norm_num) _) differentiableAt_fst,fderiv_fst,ContinuousLinearMap.comp_apply]
    rfl
  have dG(t:Bool):fderiv ℝ (read φ true t) y V=V.2:=by
    change fderiv ℝ Prod.snd y V=V.2
    have eq:fderiv ℝ (Prod.snd:Z→E) y=ContinuousLinearMap.snd ℝ E E:=fderiv_snd
    exact congrArg (fun h:Z→L[ℝ]E=>h V) eq
  cases b
  · cases term
    · simp only [Bool.false_eq_true,ite_false,pU,pV,dW,dv,neg_smul]
      abel
    · simp only [Bool.false_eq_true,ite_true,ite_false,pV,dW₁,dv,neg_smul,zero_sub]
  · simp only [ite_true,dG,hF]
    exact rfl
end
end ColdStartV13.VisitGaussianOffTreeTrueObserve
#print axioms ColdStartV13.VisitGaussianOffTreeTrueObserve.actual

