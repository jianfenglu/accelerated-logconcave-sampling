import ColdStartV13.VisitFullArrayMomentumScore
import ColdStartV13.VisitFullArraySpareDerivative
/-! Exact Gaussian covariance form of Qβ on the true momentum posterior,
in the manuscript precision p parameter. -/
namespace ColdStartV13.VisitArrayQRegression
open Real MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitFullArrayMomentumScore
open ColdStartV13.VisitPositionHessianRoot ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.GaussianConvolution
open ColdStartV13.VisitFullArraySpareDerivative
open private neg_potential_ratio gain_data from ColdStartV13.VisitFullMomentumHeatScore
open scoped ContDiff InnerProduct
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I

theorem exact_full_momentum_posterior (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 0<p) (y : X) :
    let b := precisionGain p
    retainedPrior μ b y = posterior μ (√p⁻¹) (b⁻¹ • y) := by
  intro b
  obtain ⟨hb,hb1,hσ⟩ := gain_data hp
  have hv : 0<p⁻¹ := inv_pos.mpr hp
  have he (P : X) : exponent b y P =
      (-‖P-b⁻¹ • y‖^2/(2*(√p⁻¹)^2))+(‖y‖^2/2) := by
    unfold exponent
    have h : b • (P-b⁻¹ • y) = b • P-y := by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
    rw [←h,norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_pow,
      show (1-b^2)=b^2*p⁻¹ from hσ,Real.sq_sqrt hv.le]
    have hb' : 0<b := hb
    field_simp [hb'.ne',hv.ne']
    ring
  have hh : (fun P => exponent b y P) =
      (fun P => -‖P-b⁻¹ • y‖^2/(2*(√p⁻¹)^2)) + (fun _ => ‖y‖^2/2) := funext he
  let f := fun P : X => -‖P-b⁻¹ • y‖^2/(2*(√p⁻¹)^2)
  have hI : Integrable (fun P => exp (f P)) μ := by
    refine Integrable.of_bound (by unfold f; fun_prop) 1 (ae_of_all _ fun P => ?_)
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  let : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hI
  unfold retainedPrior posterior
  rw [hh,← tilted_tilted hI]
  exact tilted_const (μ.tilted f) _

theorem exact_full_momentum_Q_covariance (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 0<p) (y u w : X) :
    let b := precisionGain p
    inner ℝ (fullQ μ b y u) w =
      (1+p)^2*covarianceBilin (retainedPrior μ b y) u w -(1+p)*inner ℝ u w := by
  intro b
  obtain ⟨hb,hb1,hσ⟩ := gain_data hp
  let v := p⁻¹
  let r := √v
  let P := smoothedPotential μ r
  let A := fun z : X => b⁻¹ • z
  let C := Real.log (HeatEquation.prefactor X (1-b^2)/HeatEquation.prefactor X v)
    -Real.log (HeatEquation.prefactor X 1)
  have hv : 0<v := inv_pos.mpr hp
  have hr : 0<r := Real.sqrt_pos.mpr hv
  have hs : 0<1-b^2 := sub_pos.mpr hb1
  have hC : 0<HeatEquation.prefactor X (1-b^2)/HeatEquation.prefactor X v := by
    unfold HeatEquation.prefactor
    positivity
  have hL : ell μ b = fun z => -P (A z)+C+‖z‖^2/2 := by
    funext z
    have hB : b • A z=z := by unfold A; rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
    have h := neg_potential_ratio μ hb hv hσ (A z)
    rw [hB] at h
    unfold ell
    rw [h,Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp]
    unfold P C r
    ring
  have hA (z : X) : HasFDerivAt A (b⁻¹ • ContinuousLinearMap.id ℝ X) z := by
    change HasFDerivAt ((b⁻¹ : ℝ) • (_root_.id : X→X)) _ z
    exact (hasFDerivAt_id z).const_smul (b⁻¹ : ℝ)
  have hQ (z : X) : HasFDerivAt (fun y : X => ‖y‖^2/2) (innerSL ℝ z) z := by
    have h := ((hasFDerivAt_id z).norm_sq.const_mul (1/2:ℝ))
    have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      change ‖x‖^2/2 = (1/2:ℝ)*‖x‖^2
      ring)
    refine h'.congr_fderiv ?_
    ext x
    simp only [smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,innerSL_apply_apply,smul_eq_mul,id_eq]
    ring
  have hFirst (z w : X) : fderiv ℝ (ell μ b) z w =
      -b⁻¹*fderiv ℝ P (A z) w+inner ℝ z w := by
    have hd := ((smoothedPotential_contDiff μ hr).differentiable (by norm_num) (A z)).hasFDerivAt
    have hh := (((hd.comp z (hA z)).neg.add_const C).add (hQ z)).fderiv
    change fderiv ℝ (fun z => -P (A z)+C+‖z‖^2/2) z = _ at hh
    rw [hL,hh]
    simp only [add_apply,neg_apply,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_eq_mul,innerSL_apply_apply]
    ring
  have hH (u w : X) : fderiv ℝ (fderiv ℝ (ell μ b)) y u w =
      -(b^2)⁻¹ * fderiv ℝ (fderiv ℝ P) (A y) u w+inner ℝ u w := by
    let L := ContinuousLinearMap.apply ℝ ℝ w
    have hD := ((ell_contDiff μ hb1).fderiv_right (m:=1) (by norm_num)).differentiable_one y
    have hZ := (L.hasFDerivAt.comp y hD.hasFDerivAt).fderiv
    change fderiv ℝ (fun z => fderiv ℝ (ell μ b) z w) y = _ at hZ
    simp_rw [hFirst] at hZ
    have hP := ((smoothedPotential_contDiff μ hr).fderiv_right (m:=1) (by norm_num)).differentiable_one (A y)
    have h := ((((L.hasFDerivAt.comp (A y) hP.hasFDerivAt).comp y (hA y)).const_mul (-b⁻¹)).add
      ((innerSL ℝ w).hasFDerivAt (x:=y))).fderiv
    change fderiv ℝ (fun z => -b⁻¹ * fderiv ℝ P (A z) w + inner ℝ w z) y = _ at h
    have he := congrArg (fun C : X →L[ℝ] ℝ => C u) hZ
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply] at he
    have he' (z : X) : inner ℝ z w = inner ℝ w z := real_inner_comm w z
    simp_rw [he'] at he
    rw [h] at he
    rw [← he]
    simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      map_smul,L,ContinuousLinearMap.apply_apply,innerSL_apply_apply,real_inner_comm w u]
    field_simp [hb.ne']
    ring
  have hH₂ := posterior_hessian_eq μ hr (A y) u w
  have hr2 : r^2=v := Real.sq_sqrt hv.le
  have hr4 : r^4=v^2 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,hr2]
  have hb2 : b^2=p/(1+p) := Real.sq_sqrt (by positivity)
  unfold fullQ
  rw [smul_apply,real_inner_smul_left,hessianOp_inner,hH,hH₂,hr2,hr4,
    exact_full_momentum_posterior μ hp]
  change (b^2)⁻¹*(-(b^2)⁻¹*(v⁻¹*inner ℝ u w-(v^2)⁻¹*
    covarianceBilin (posterior μ r (A y)) u w)+inner ℝ u w) =
    (1+p)^2*covarianceBilin (posterior μ r (A y)) u w-(1+p)*inner ℝ u w
  rw [hb2]
  dsimp only [v]
  field_simp [hp.ne',(show (1:ℝ)+p≠0 by positivity)]
  ring

end
end ColdStartV13.VisitArrayQRegression
open ColdStartV13.VisitArrayQRegression
