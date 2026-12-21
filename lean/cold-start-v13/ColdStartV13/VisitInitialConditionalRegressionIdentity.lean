import ColdStartV13.VisitInitialRawMarkDerivative
import ColdStartV13.VisitInitialSourceQSymmetry
import ColdStartV13.GaussianConvolution

namespace ColdStartV13.VisitInitialConditionalRegressionIdentity
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialSourceQSymmetry
open ColdStartV13.VisitFullMomentumHeatScore ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianPosterior
open private gain_data neg_potential_ratio standard_ell_zero from ColdStartV13.VisitFullMomentumHeatScore
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "G" => stdGaussian X

/-- Second derivative under the literal V=βY coordinate scaling. -/
theorem second_scalar_pull (f : X→ℝ) (hf : ContDiff ℝ 2 f) (a : ℝ) (y v w : X) :
    fderiv ℝ (fderiv ℝ (fun x=>f (a • x))) y v w =
      a^2 * fderiv ℝ (fderiv ℝ f) (a • y) v w := by
  let S : X→L[ℝ]X := a • ContinuousLinearMap.id ℝ X
  let T : (X→L[ℝ]ℝ)→L[ℝ](X→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ X X ℝ).flip S
  have he : fderiv ℝ (fun x=>f (a • x)) =
      (fun x=>T (fderiv ℝ f (S x))) := by
    funext x
    change fderiv ℝ (f ∘ S) x=(fderiv ℝ f (S x)).comp S
    simpa only [S.fderiv] using
      (fderiv_comp x (hf.differentiable (by norm_num) (S x)) S.differentiableAt)
  have hD := ((hf.fderiv_right (m:=1) (by norm_num)).differentiable_one (S y)).hasFDerivAt
  have hh := (T.hasFDerivAt.comp y (hD.comp y S.hasFDerivAt)).fderiv
  rw [he]
  change fderiv ℝ (T ∘ fderiv ℝ f ∘ S) y v w = _
  rw [hh]
  change fderiv ℝ (fderiv ℝ f) (a • y) (a • v) (a • w)=_
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

/-- Quadratic scalar log-density part, in the same Euclidean metric. -/
theorem second_quad (a : ℝ) (x v w : X) :
    fderiv ℝ (fderiv ℝ (fun y : X=>a*‖y‖^2/2)) x v w = a*⟪v,w⟫_ℝ := by
  have h (y : X) : HasFDerivAt (fun z : X=>a*‖z‖^2/2)
      (a • innerSL ℝ y) y := by
    have he : (fun z : X=>a*‖z‖^2/2)=(fun z : X=>(a/2)*‖z‖^2) := funext (fun z=>by ring)
    rw [he]
    convert (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (a/2) using 1
    ext z
    simp only [smul_apply,smul_eq_mul,innerSL_apply_apply]
    ring
  have h₁ : fderiv ℝ (fun y : X=>a*‖y‖^2/2) = a • innerSL ℝ :=
    funext (fun y=>(h y).fderiv)
  rw [h₁]
  let L : X→L[ℝ](X→L[ℝ]ℝ) := a • innerSL ℝ
  have hL : fderiv ℝ (⇑L) x=L := L.fderiv
  change fderiv ℝ (⇑L) x v w=L v w
  exact congrArg (fun D : X→L[ℝ](X→L[ℝ]ℝ)=>D v w) hL

/-- Analytic Gaussian baseline at precision r²=1/p in the actual
normalized physical coordinate. The additive constant is explicit
but irrelevant to the quadratic Hessian. -/
theorem standard_heat_quadratic {p : ℝ} (hp : 0<p) :
    let b := precisionGain p
    let C := Real.log (HeatEquation.prefactor X (1-b^2)/HeatEquation.prefactor X p⁻¹)-
      Real.log (HeatEquation.prefactor X 1)
    smoothedPotential G (√p⁻¹) = fun y=>C+(b^2)*‖y‖^2/2 := by
  intro b C
  obtain ⟨hb,hb₁,hσ⟩ := gain_data hp
  have hv : 0<p⁻¹ := inv_pos.mpr hp
  have hC : 0 < HeatEquation.prefactor X (1-b^2)/HeatEquation.prefactor X p⁻¹ := by
    unfold HeatEquation.prefactor
    positivity
  funext y
  have h := standard_ell_zero (I:=Fin d) hb₁ (b • y)
  unfold ell at h
  rw [neg_potential_ratio G hb hv hσ,Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp,
    norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_pow] at h
  dsimp [C]
  linarith

/-- Exact conditional Q covariance identity, tested in arbitrary
physical momentum directions at actual normalized observed momentum. -/
theorem sourceQ_covariance (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {p : ℝ} (hp : 0<p) (x y v w : X) :
    let b := precisionGain p
    let μ := Λ.condKernel x
    ⟪sourceQ Λ p (x,b • y) v,w⟫_ℝ =
      (1+p)^2*covarianceBilin (posterior μ (√p⁻¹) y) v w-(1+p)*⟪v,w⟫_ℝ := by
  intro b μ
  let r := √p⁻¹
  let f := ell μ b
  let fG := smoothedPotential G r
  let fP := smoothedPotential μ r
  let : IsProbabilityMeasure μ := inferInstance
  obtain ⟨hb,hb₁,_⟩ := gain_data hp
  have hF : ContDiff ℝ 2 f := ell_contDiff μ hb₁
  have hr : 0<r := Real.sqrt_pos.mpr (inv_pos.mpr hp)
  have hDg : ContDiff ℝ 2 fG := smoothedPotential_contDiff G hr
  have hDp : ContDiff ℝ 2 fP := smoothedPotential_contDiff μ hr
  have hpull : (fun y=>f (b • y))=fG-fP :=
    funext (actual_precision_likelihood_pullback μ hp)
  have hDe : fderiv ℝ (fG-fP)=fderiv ℝ fG-fderiv ℝ fP := by
    funext z
    exact ((hDg.differentiable (by norm_num) z).hasFDerivAt.sub
      (hDp.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have hDₑ := ((hDg.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt.sub
    ((hDp.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt
  let C₀ := Real.log (HeatEquation.prefactor X (1-b^2)/HeatEquation.prefactor X p⁻¹)-
    Real.log (HeatEquation.prefactor X 1)
  have hQuadr : fG=fun z=>C₀+b^2*‖z‖^2/2 := standard_heat_quadratic (d:=d) hp
  have hQd : fderiv ℝ (fun z : X=>C₀+b^2*‖z‖^2/2) =
      fderiv ℝ (fun z : X=>b^2*‖z‖^2/2) := funext (fun z=>fderiv_const_add C₀)
  have hG2 : fderiv ℝ (fderiv ℝ fG) y v w=b^2*⟪v,w⟫_ℝ := by
    rw [hQuadr,hQd]
    exact second_quad _ y v w
  have hscale := second_scalar_pull f hF b y v w
  rw [hpull,hDe,hDₑ.fderiv] at hscale
  change fderiv ℝ (fderiv ℝ fG) y v w - fderiv ℝ (fderiv ℝ fP) y v w =
    b^2*fderiv ℝ (fderiv ℝ f) (b • y) v w at hscale
  rw [hG2,posterior_hessian_eq μ hr] at hscale
  change ⟪scaledHessian f b⁻¹ (b • y) v,w⟫_ℝ=_
  rw [scaledHessian_inner f hF]
  have hbsq : b^2=p/(1+p) := by
    change (√(p/(1+p)))^2=p/(1+p)
    rw [Real.sq_sqrt (by positivity)]
  have hrsq : r^2=p⁻¹ := Real.sq_sqrt (by positivity)
  have hrpow : r^4=(p⁻¹)^2 := by rw [show r^4=(r^2)^2 by ring,hrsq]
  rw [hrsq,hrpow] at hscale
  let D := fderiv ℝ (fderiv ℝ f) (b • y) v w
  let cov := covarianceBilin (posterior μ r y) v w
  let ell := ⟪v,w⟫_ℝ
  have h1 : b^2*D = (b^2-p)*ell + p^2*cov := by
    have he : ((p⁻¹)^2)⁻¹=p^2 := by rw [←inv_pow,inv_inv]
    rw [inv_inv, he] at hscale
    change b^2*ell-(p*ell-p^2*cov)=b^2*D at hscale
    linarith
  change (b⁻¹)^2*D=(1+p)^2*cov-(1+p)*ell
  calc
    _ = (b^2)⁻¹*(b^2)⁻¹*(b^2*D) := by
      field_simp [hb.ne']
    _ = _ := by
      rw [h1,hbsq]
      field_simp [hp.ne',show (1:ℝ)+p≠0 by positivity]
      ring

#print axioms second_scalar_pull
#print axioms second_quad
#print axioms standard_heat_quadratic
#print axioms sourceQ_covariance
end
end ColdStartV13.VisitInitialConditionalRegressionIdentity
