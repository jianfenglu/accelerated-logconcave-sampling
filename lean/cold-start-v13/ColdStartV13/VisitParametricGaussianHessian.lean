import ColdStartV13.HeatPosteriorJointMoments

/-!
# Borel Gaussian momentum Hessian with a moving physical gain

The latent fibre need not have any moments. The only parameter
functions used below are the actual gain and standard deviation.
Representing the posterior covariance by a displaced Gaussian
likelihood yields joint measurability without an eigenbasis choice
or differentiation of a parameter-dependent conditional law.
-/
namespace ColdStartV13.VisitParametricGaussianHessian

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianConvolution
open private posterior_moments from ColdStartV13.HeatTail
open scoped RealInnerProductSpace ProbabilityTheory
noncomputable section
variable {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gainPrior (μ : Measure E) (a : P → ℝ) (p : P) : Measure E :=
  μ.map (fun x => a p • x)

def relativeKernel (a r : P → ℝ) (z : (P×E)×E) : ℝ :=
  exp (-‖a z.1.1 • z.2-z.1.2‖^2/(2*(r z.1.1)^2))

def kernelTest (μ : Measure E) (a r : P → ℝ) (h : E → ℝ) (q : P×E) : ℝ :=
  (∫ x, relativeKernel a r (q,x)*h (a q.1 • x-q.2) ∂μ) /
    (∫ x, relativeKernel a r (q,x) ∂μ)

theorem kernelTest_measurable (μ : Measure E) [IsFiniteMeasure μ]
    {a r : P → ℝ} (ha : Measurable a) (hr : Measurable r) {h : E → ℝ} (hh : Measurable h) :
    Measurable (kernelTest μ a r h) := by
  have hm : Measurable (relativeKernel (E:=E) a r) := by
    unfold relativeKernel
    fun_prop
  have he : Measurable (fun z : (P×E)×E => h (a z.1.1 • z.2-z.1.2)) := by fun_prop
  unfold kernelTest
  exact (hm.mul he).stronglyMeasurable.integral_prod_right'.measurable.div
    hm.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace P] [FiniteDimensional ℝ E] in
theorem kernelTest_eq_posterior (μ : Measure E) (a r : P → ℝ) {h : E → ℝ}
    (hh : Measurable h) (p : P) (y : E) :
    kernelTest μ a r h (p,y) = ∫ x, h (x-y) ∂posterior (gainPrior μ a p) (r p) y := by
  have hA : Measurable (fun z : E => a p • z) := by fun_prop
  have hW : Measurable (fun z : E => exp (-‖z-y‖^2/(2*(r p)^2))) := by fun_prop
  have hWV : Measurable (fun z : E => exp (-‖z-y‖^2/(2*(r p)^2))*h (z-y)) := by fun_prop
  unfold kernelTest posterior
  rw [integral_tilted]
  let Z := ∫ x : E, exp (-‖x-y‖^2/(2*(r p)^2)) ∂gainPrior μ a p
  calc
    _ = (∫ x : E, exp (-‖x-y‖^2/(2*(r p)^2))*h (x-y) ∂gainPrior μ a p) / Z := by
      unfold Z gainPrior
      rw [integral_map hA.aemeasurable hW.aestronglyMeasurable,
        integral_map hA.aemeasurable hWV.aestronglyMeasurable]
      rfl
    _ = _ := by
      rw [←integral_div]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change exp (-‖x-y‖^2/(2*(r p)^2))*h (x-y)/Z =
          (exp (-‖x-y‖^2/(2*(r p)^2))/Z)*h (x-y)
        ring

def parametricCovariance (μ : Measure E) (a r : P → ℝ) (e g : E) (q : P×E) : ℝ :=
  kernelTest μ a r (fun x => ⟪e,x⟫*⟪g,x⟫) q -
    kernelTest μ a r (fun x => ⟪e,x⟫) q * kernelTest μ a r (fun x => ⟪g,x⟫) q

theorem parametricCovariance_measurable (μ : Measure E) [IsFiniteMeasure μ]
    {a r : P → ℝ} (ha : Measurable a) (hr : Measurable r) (e g : E) :
    Measurable (parametricCovariance μ a r e g) := by
  unfold parametricCovariance
  exact (kernelTest_measurable μ ha hr (by fun_prop)).sub
    ((kernelTest_measurable μ ha hr (by fun_prop)).mul (kernelTest_measurable μ ha hr (by fun_prop)))

omit [MeasurableSpace P] in
theorem parametricCovariance_eq (μ : Measure E) [IsProbabilityMeasure μ]
    (a r : P → ℝ) (e g : E) (p : P) (y : E) (hr : 0 < r p) :
    parametricCovariance μ a r e g (p,y) = covarianceBilin (posterior (gainPrior μ a p) (r p) y) e g := by
  let ν := gainPrior μ a p
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun x : E => a p • x) μ from by fun_prop)).mpr inferInstance
  have hr2 := sq_pos_of_pos hr
  let K := posterior ν (r p) y
  have hK : K = HeatEquation.posterior ν ((r p)^2) y := rfl
  obtain ⟨hpK,hX,_,_⟩ := posterior_moments ν hr2 y
  rw [←hK] at hpK hX
  let fe := fun x : E => ⟪e,x⟫
  let fg := fun x : E => ⟪g,x⟫
  have he : MemLp fe 2 K := hX.const_inner e
  have hg : MemLp fg 2 K := hX.const_inner g
  have hE : MemLp (fun x => ⟪e,x-y⟫) 2 K := (hX.sub (memLp_const y)).const_inner e
  have hG : MemLp (fun x => ⟪g,x-y⟫) 2 K := (hX.sub (memLp_const y)).const_inner g
  unfold parametricCovariance
  rw [kernelTest_eq_posterior μ a r (by fun_prop),kernelTest_eq_posterior μ a r (by fun_prop),
      kernelTest_eq_posterior μ a r (by fun_prop)]
  change (∫ x : E, ⟪e,x-y⟫*⟪g,x-y⟫ ∂K)-
    (∫ x : E, ⟪e,x-y⟫ ∂K)*(∫ x : E, ⟪g,x-y⟫ ∂K) = covarianceBilin K e g
  have hCov := covariance_eq_sub hE hG
  change cov[fun x : E => ⟪e,x-y⟫,fun x : E => ⟪g,x-y⟫;K] =
    (∫ x : E, ⟪e,x-y⟫*⟪g,x-y⟫ ∂K)-(∫ x : E, ⟪e,x-y⟫ ∂K)*(∫ x : E, ⟪g,x-y⟫ ∂K) at hCov
  rw [←hCov,covarianceBilin_apply_eq_cov hX]
  simp_rw [inner_sub_right]
  rw [covariance_sub_const_left (he.integrable (by norm_num)),
    covariance_sub_const_right (hg.integrable (by norm_num))]

def parametricHessian (μ : Measure E) (a r : P → ℝ) (e g : E) (q : P×E) : ℝ :=
  ((r q.1)^2)⁻¹*⟪e,g⟫ - ((r q.1)^4)⁻¹*parametricCovariance μ a r e g q

theorem parametricHessian_measurable (μ : Measure E) [IsFiniteMeasure μ]
    {a r : P → ℝ} (ha : Measurable a) (hr : Measurable r) (e g : E) :
    Measurable (parametricHessian μ a r e g) := by
  unfold parametricHessian
  have hm : Measurable (fun q : P×E => r q.1) := hr.comp measurable_fst
  exact (((hm.pow_const 2).inv).mul_const _).sub
    (((hm.pow_const 4).inv).mul (parametricCovariance_measurable μ ha hr e g))

omit [MeasurableSpace P] in
theorem parametricHessian_eq (μ : Measure E) [IsProbabilityMeasure μ]
    (a r : P → ℝ) (e g : E) (p : P) (y : E) (hr : 0 < r p) :
    parametricHessian μ a r e g (p,y) =
      fderiv ℝ (fderiv ℝ (smoothedPotential (gainPrior μ a p) (r p))) y e g := by
  have : IsProbabilityMeasure (gainPrior μ a p) := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun x : E => a p • x) μ from by fun_prop)).mpr inferInstance
  rw [posterior_hessian_eq _ hr,parametricHessian,parametricCovariance_eq μ a r e g p y hr]

end
end ColdStartV13.VisitParametricGaussianHessian
