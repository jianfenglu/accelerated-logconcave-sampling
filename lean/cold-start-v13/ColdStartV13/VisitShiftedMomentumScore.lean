import ColdStartV13.HeatPosteriorScoreMean
import ColdStartV13.HeatWeakRootUpper
import ColdStartV13.HeatNoiseScore
import ColdStartV13.VisitExactOUProjectionDerivative

namespace ColdStartV13.VisitShiftedMomentumScore
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.HeatNoiseScore ColdStartV13.HeatPosteriorScoreMean
open ColdStartV13.OUIntegratedMark ColdStartV13.OUJointMark ColdStartV13.OUGradientBudget
open ColdStartV13.GibbsCurvature (gibbs gibbs_probability)
open private memLp_two_tilt from ColdStartV13.HeatWeakRootUpper
open private posteriorPotential_hasFDerivAt from ColdStartV13.HeatPosteriorScoreMean
open private clock_pos from ColdStartV13.OUIntegratedMark
open scoped RealInnerProductSpace Gradient MeasureTheory ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

/-- Fixed retained fibre. The genuine posterior Stein identity for a
differentiable high absolute potential requires its score in L², not
global bounded Hessian or convexity. -/
private theorem posterior_stein (U : E → ℝ) (hU : Differentiable ℝ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (hG : MemLp (gradient U) 2 (gibbs U)) {s : ℝ} (hs : 0<s) (y : E) :
    let P := GaussianConvolution.posterior (gibbs U) (Real.sqrt s) y
    Integrable (gradient U) P ∧
      s⁻¹ • ((∫ x, x ∂P)-y) = -(∫ x, gradient U x ∂P) := by
  intro P
  have := gibbs_probability hZ
  have hP : HeatEquation.posterior (gibbs U) s y = P := by
    unfold P HeatEquation.posterior GaussianConvolution.posterior
    rw [Real.sq_sqrt hs.le]
  obtain ⟨hProb,hX⟩ := PosteriorMoments.position_memLp (gibbs U) (Real.sqrt_pos.mpr hs) y
  change IsProbabilityMeasure P at hProb
  change MemLp (id : E → E) 2 P at hX
  let ell := fun x : E => -‖x-y‖^2/(2*s)
  have hEll : Continuous ell := (((continuous_id.sub continuous_const).norm.pow 2).neg).div_const _
  have hL (x : E) : ell x ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hI : Integrable (fun x => Real.exp (ell x)) (gibbs U) :=
    Integrable.of_bound hEll.rexp.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (hL x))
  have hg : MemLp (gradient U) 2 P := hP ▸ memLp_two_tilt hEll hL hI hG
  have hi := hg.integrable (by norm_num : 1≤(2:ENNReal))
  refine ⟨hi,?_⟩
  let W := posteriorPotential U s y
  have hPW : P = GaussianGibbsIBP.gibbs W := hP.symm.trans (posterior_eq_precision hZ hs y)
  let f := fun x : E => gradient U x + s⁻¹ • (x-y)
  have hx := hX.sub (memLp_const y)
  have hfm : MemLp f 2 P := hg.add (hx.const_smul s⁻¹)
  have hfi := hfm.integrable (by norm_num : 1≤(2:ENNReal))
  have hz : (∫ x, f x ∂P) = 0 := by
    apply ext_inner_left ℝ
    intro e
    rw [inner_zero_right,←integral_inner hfi]
    have hDE (x : E) : fderiv ℝ W x e = ⟪e,f x⟫_ℝ := by
      rw [(posteriorPotential_hasFDerivAt hU s y x).fderiv]
      simp only [f,add_apply,smul_apply,smul_eq_mul,
        innerSL_apply_apply,inner_add_right,inner_smul_right,inner_gradient_right,
        RCLike.conj_to_real,real_inner_comm (x-y) e]
    have hSe : MemLp (fun x => fderiv ℝ W x e) 2 P := by
      simp_rw [hDE]
      exact hfm.const_inner e
    rw [hPW] at hSe
    have hb := GaussianGibbsIBP.integral_fderiv_eq_integral_score_mul W (fun _ => 1) e
      (fun x => (posteriorPotential_hasFDerivAt hU s y x).differentiableAt)
      (differentiable_const 1) (posteriorPotential_integrable hU.continuous hZ hs y)
      hSe (by rw [←hPW]; exact memLp_const 1) (by simp)
    have h0 : (fun x : E => fderiv ℝ (fun _ : E => (1:ℝ)) x e) = (fun _ => 0) := by
      funext x
      rw [(hasFDerivAt_const (1:ℝ) x).fderiv]
      rfl
    rw [h0,integral_zero] at hb
    simpa only [←hPW,hDE,mul_one] using hb.symm
  change (∫ x, gradient U x + s⁻¹ • (x-y) ∂P) = 0 at hz
  have ha : Integrable (fun x : E => s⁻¹ • (x-y)) P := (hx.integrable (by norm_num)).smul _
  have hb : Integrable (fun x : E => x) P := hX.integrable (by norm_num)
  rw [integral_add hi ha,integral_smul,integral_sub hb (integrable_const y),integral_const,
    probReal_univ,one_smul] at hz
  exact eq_neg_of_add_eq_zero_right hz

/-- The relative momentum score of the actual OU-smoothed Gibbs fibre is
the OU projection of the high relative momentum score times the actual
gain ratio. No conditional-score identity is assumed. -/
theorem actual_weighted_momentum (U : E → ℝ) (hU : Differentiable ℝ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (hG : MemLp (gradient U) 2 (gibbs U)) {t : ℝ} (ht : 0<t) (o : E) :
    o + Real.exp t • logDensityScore (gibbs U) (clock t) (Real.exp t • o)
      = Real.exp (-t) • ouMark (gibbs U) (fun x => x-gradient U x) t o := by
  have := gibbs_probability hZ
  let s := clock t
  let y := Real.exp t • o
  let P := GaussianConvolution.posterior (gibbs U) (Real.sqrt s) y
  have hs : 0 < s := clock_pos ht
  obtain ⟨hp, hx⟩ := PosteriorMoments.position_memLp (gibbs U) (Real.sqrt_pos.mpr hs) y
  change IsProbabilityMeasure P at hp
  change MemLp (id : E → E) 2 P at hx
  obtain ⟨hg,hS⟩ := posterior_stein U hU hZ hG hs y
  let d := logDensityScore (gibbs U) s y
  have hD : d = s⁻¹ • ((∫ x, x ∂P)-y) := logDensityScore_eq (gibbs U) hs y
  have hg' : -(∫ x, gradient U x ∂P) = d := hS.symm.trans hD.symm
  have hx' : (∫ x, x ∂P) = y+s • d := by
    rw [hD,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    abel
  change o + Real.exp t • d = Real.exp (-t) • (∫ x, x-gradient U x ∂P)
  have hxI : Integrable (fun x : E => x) P := hx.integrable (by norm_num)
  change Integrable (gradient U) P at hg
  rw [integral_sub hxI hg,sub_eq_add_neg,hg',hx',add_assoc,
    show s • d + d = (s+1) • d by rw [add_smul,one_smul]]
  change o + Real.exp t • d = Real.exp (-t) • (Real.exp t • o + _)
  simp only [smul_add,smul_smul]
  have ht1 : Real.exp (-t)*Real.exp t = 1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have ht2 : Real.exp (-t)*(s+1) = Real.exp t := by
    rw [show s+1=Real.exp (2*t) by simp [s,clock],←Real.exp_add]
    congr 1
    ring
  rw [ht1,one_smul,ht2]

/-- Gradient of the literal low log density relative to standard Gaussian.
The OU Jacobian and Gaussian normalizing constants are independent of o. -/
theorem relative_ou_log_gradient (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (o : E) :
    gradient (fun y : E => (1/2:ℝ)*‖y‖^2 +
      Real.log (HeatEquation.density μ (clock t) (Real.exp t • y))) o =
      o + Real.exp t • logDensityScore μ (clock t) (Real.exp t • o) := by
  let D := HeatEquation.density μ (clock t)
  have hD := HeatEquation.gaussian_density_contDiff_pos μ (clock_pos ht)
  have hlog : Differentiable ℝ (fun x => Real.log (D x)) :=
    hD.1.differentiable (by norm_num) |>.log (fun x => (hD.2 x).ne')
  have h0 := (hasFDerivAt_id o).norm_sq.const_mul (1/2:ℝ)
  have h1 := (hlog (Real.exp t • o)).hasFDerivAt.comp o
    ((hasFDerivAt_id o).const_smul (Real.exp t))
  have h := (h0.add h1).fderiv
  apply ext_inner_right ℝ
  intro e
  rw [inner_gradient_left]
  change fderiv ℝ (fun y : E => (1/2:ℝ)*‖y‖^2+Real.log (D (Real.exp t • y))) o = _ at h
  rw [h,inner_add_left,inner_smul_left]
  change _ = ⟪o,e⟫_ℝ + Real.exp t * ⟪(toDual ℝ E).symm (fderiv ℝ (fun x => Real.log (D x)) (Real.exp t • o)),e⟫_ℝ
  rw [toDual_symm_apply]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,id_eq,innerSL_apply_apply,map_smul,smul_eq_mul]
  ring

/-- On the actual common tape, conditional on the retained coordinate
and the low physical OU read, the high relative momentum score projects
to the true gradient of the lower density with exactly one gain ratio. -/
theorem retained_weighted_momentum {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (U : A → E → ℝ) (hk : ∀ a, κ a = gibbs (U a))
    (hU : ∀ a, Differentiable ℝ (U a))
    (hZ : ∀ a, Integrable (fun x => Real.exp (-(U a x))) volume)
    (hG : ∀ a, MemLp (gradient (U a)) 2 (κ a))
    (hm : StronglyMeasurable (fun z : A×E => z.2-gradient (U z.1) z.2))
    (hi : Integrable (fun z : A×E => z.2-gradient (U z.1) z.2) (ν ⊗ₘ κ))
    {t : ℝ} (ht : 0<t) :
    let μ := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
    let Z := fun z : A×(E×E) => (z.1,observedPair t z.2)
    let m := (inferInstance : MeasurableSpace (A×E)).comap Z
    (fun z : A×(E×E) => gradient (fun y : E => (1/2:ℝ)*‖y‖^2 +
      Real.log (HeatEquation.density (κ z.1) (clock t) (Real.exp t • y))) (Z z).2) =ᵐ[μ]
      fun z => Real.exp (-t) • μ[fun q : A×(E×E) => q.2.1-gradient (U q.1) q.2.1 | m] z := by
  intro μ Z m
  have he := VisitExactOUProjectionDerivative.retained_physical_ou_condExp ν κ ht hm hi
  filter_upwards [he] with z hz
  rw [hz,relative_ou_log_gradient (κ z.1) ht]
  have hgz := hG z.1
  rw [hk z.1] at hgz ⊢
  exact actual_weighted_momentum (U z.1) (hU z.1) (hZ z.1) hgz ht (Z z).2

end
end ColdStartV13.VisitShiftedMomentumScore
#print axioms ColdStartV13.VisitShiftedMomentumScore.actual_weighted_momentum

#print axioms ColdStartV13.VisitShiftedMomentumScore.relative_ou_log_gradient
#print axioms ColdStartV13.VisitShiftedMomentumScore.retained_weighted_momentum
