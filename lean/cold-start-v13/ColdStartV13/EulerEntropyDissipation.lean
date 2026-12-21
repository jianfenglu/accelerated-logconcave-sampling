import ColdStartV13.EulerMixtureFisher

/-!
# Positive-time Gaussian conditional work

The noise velocity in an Euler interpolation is integrated against
its actual endpoint score. This uses conditional expectation from the
same Gaussian joint law, rather than invoking a Langevin semigroup.
-/

namespace ColdStartV13.EulerEntropyDissipation

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Metric
open ColdStartV13.HeatPosteriorJointMoments ColdStartV13.EulerMixtureFisher
open ColdStartV13.EulerMixtureDensity ColdStartV13.ExactLMCMixing ColdStartV13.ApproxLMCTransfer
open scoped RealInnerProductSpace ENNReal NNReal ProbabilityTheory Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

def observationLogGradient (p : Measure E) (τ : ℝ) : E → E :=
  gradient (fun y => Real.log (HeatEquation.density p τ y))

/-- The additive Gaussian velocity conditional on its endpoint is
the negative log-density gradient of the endpoint law. -/
theorem observationLogGradient_eq (p : Measure E) [IsProbabilityMeasure p] {τ : ℝ}
    (hτ : 0 < τ) (y : E) :
    observationLogGradient p τ y =
      τ⁻¹ • ((∫ x, x ∂(GaussianConvolution.posterior p (Real.sqrt τ) y))-y) := by
  let R := GaussianConvolution.posterior p (Real.sqrt τ) y
  let C := HeatEquation.prefactor E τ
  have hC : 0 < C := by unfold C HeatEquation.prefactor; positivity
  have hR : R = p.tilted (fun x => -‖x-y‖^2/(2*τ)) := by
    unfold R GaussianConvolution.posterior
    rw [Real.sq_sqrt hτ.le]
  have h := Reuse.Samplinglib.GaussianConvolutionRegularity.gaussian_convolution_derivatives p hτ hC
  have hQ : ∀ v, fderiv ℝ (fun z => -Real.log (C*∫ x, Real.exp (-‖z-x‖^2/(2*τ)) ∂p)) y v =
      inner ℝ (y-∫ x, x ∂(p.tilted (fun x => -‖x-y‖^2/(2*τ)))) v/τ := h.2.1 y
  rw [← hR] at hQ
  have he : (fun z => -Real.log (C*∫ x, Real.exp (-‖z-x‖^2/(2*τ)) ∂p)) =
      -(fun z => Real.log (HeatEquation.density p τ z)) := by
    funext z
    unfold HeatEquation.density HeatEquation.normalizer HeatEquation.weight C
    simp only [norm_sub_rev z,Pi.neg_apply]
  rw [he,fderiv_neg] at hQ
  apply (toDual ℝ E).injective
  ext v
  unfold observationLogGradient
  rw [toDual_gradient, map_smul]
  change fderiv ℝ (fun z => Real.log (HeatEquation.density p τ z)) y v =
    τ⁻¹*inner ℝ ((∫ x, x ∂R)-y) v
  have hh := hQ v
  change -(fderiv ℝ (fun z => Real.log (HeatEquation.density p τ z)) y v) =
    inner ℝ (y-∫ x, x ∂R) v/τ at hh
  rw [inner_sub_left, div_eq_mul_inv] at hh
  rw [inner_sub_left]
  linarith only [hh]

/-- Conditional Gaussian work tested against a bounded operator field.
The result is the endpoint logarithmic score paired with that same
field in the actual observation law. -/
theorem gaussian_noise_work (p : Measure E) [IsProbabilityMeasure p]
    {τ : ℝ} (hτ : 0 < τ) {F : E → E →L[ℝ] ℝ} (hF : Measurable F)
    {B : ℝ} (_hB : 0 ≤ B) (hFB : ∀ y, ‖F y‖ ≤ B) :
    (∫ z : E × E, F (z.1+Real.sqrt τ • z.2) ((Real.sqrt τ)⁻¹ • z.2) ∂(p.prod (stdGaussian E))) =
      -(∫ y, F y (observationLogGradient p τ y) ∂HeatTail.heatLaw p τ) := by
  let H := fun z : E×E => F z.1 (τ⁻¹ • (z.1-z.2))
  have hm : Measurable H :=
    (isBoundedBilinearMap_apply (𝕜:=ℝ) (F:=ℝ)).continuous.measurable.comp
      ((hF.comp measurable_fst).prodMk (by fun_prop))
  have hs : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hEq (z : E×E) : H (z.1+Real.sqrt τ • z.2,z.1) =
      F (z.1+Real.sqrt τ • z.2) ((Real.sqrt τ)⁻¹ • z.2) := by
    unfold H
    simp only [add_sub_cancel_left,smul_smul]
    congr 1
    have he : τ⁻¹*Real.sqrt τ = (Real.sqrt τ)⁻¹ := by
      field_simp [hs,hτ.ne']
      exact Real.sq_sqrt hτ.le
    rw [he]
  have hI : Integrable (fun z => H (z.1+Real.sqrt τ • z.2,z.1)) (p.prod (stdGaussian E)) := by
    have hN : Integrable (fun z : E => ‖z‖) (stdGaussian E) :=
      (IsGaussian.integrable_id (μ:=stdGaussian E)).norm
    refine ((hN.comp_snd p).const_mul (B*(Real.sqrt τ)⁻¹)).mono'
      (hm.comp (by fun_prop)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [hEq]
    refine ((F (z.1+Real.sqrt τ • z.2)).le_opNorm _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_assoc]
    gcongr
    exact hFB _
  have hJ := gaussian_posterior_integral_joint p hτ hm hI
  simp_rw [hEq] at hJ
  rw [← hJ, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let R := GaussianConvolution.posterior p (Real.sqrt τ) y
  have hR : R = p.tilted (fun x => -‖x-y‖^2/(2*τ)) := by
    unfold R GaussianConvolution.posterior
    rw [Real.sq_sqrt hτ.le]
  have hC : 0 < HeatEquation.prefactor E τ := by unfold HeatEquation.prefactor; positivity
  have h := Reuse.Samplinglib.GaussianConvolutionRegularity.gaussian_convolution_derivatives p hτ hC
  have ⟨hP,hP2⟩ := h.1 y
  change IsProbabilityMeasure (p.tilted (fun x => -‖x-y‖^2/(2*τ))) at hP
  change MemLp (fun x : E => x) 2 (p.tilted (fun x => -‖x-y‖^2/(2*τ))) at hP2
  rw [← hR] at hP hP2
  have hXi : Integrable (fun x : E => x) R := hP2.integrable (by norm_num)
  have hYXi : Integrable (fun x : E => y-x) R := (integrable_const _).sub hXi
  have hInt : (∫ x, τ⁻¹ • (y-x) ∂R) = τ⁻¹ • (y-∫ x, x ∂R) := by
    rw [integral_smul, integral_sub (integrable_const _) hXi]
    simp
  change (∫ x, F y (τ⁻¹ • (y-x)) ∂R) = -F y (observationLogGradient p τ y)
  have heval : (∫ x, F y (τ⁻¹ • (y-x)) ∂R) = F y (∫ x, τ⁻¹ • (y-x) ∂R) := by
    simpa only [Pi.smul_apply] using (F y).integral_comp_comm (hYXi.smul τ⁻¹)
  rw [heval, hInt, observationLogGradient_eq p hτ y]
  change F y (τ⁻¹ • (y-∫ x, x ∂R)) = _
  rw [show y-(∫ x, x ∂R) = -((∫ x, x ∂R)-y) by abel,smul_neg,map_neg]

omit [CompleteSpace E] in
/-- Bounded test chain rule from the checked moving-center density
velocity. The time derivative is the actual density function, not an
assumed integration weight. -/
theorem bounded_test_density_rate (g : E → E) (hg : Measurable g) (hg1 : ∀ x, ‖g x‖ ≤ ‖x‖)
    (μ : Measure E) [IsProbabilityMeasure μ] (hgI : Integrable g μ)
    {θ : ℝ} (hθ : 0 < θ) (hM : Integrable (fun x => Real.exp (θ*‖x‖^2)) μ)
    {t : ℝ} (ht : 0 < t) {f : E → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : 0 ≤ B) (hfBound : ∀ y, ‖f y‖ ≤ B) :
    HasDerivAt (fun u => ∫ y, f y ∂interpolationLaw g u μ)
      (∫ y, f y * densityVelocity g μ t y ∂(volume : Measure E)) t := by
  let a := t/2
  let b := 2*t
  let S := Icc a b
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := by unfold a b; linarith
  have hS : S ∈ 𝓝 t := Icc_mem_nhds (by unfold a; linarith) (by unfold b; linarith)
  have htS : t ∈ S := ⟨by unfold a; linarith,by unfold b; linarith⟩
  obtain ⟨C,η,hC,hη,hd⟩ := density_velocity_gauss_envelope g hg hg1 μ hθ hM ha hab
  let M := fun y : E => (B*C)*((1+‖y‖^2)*Real.exp (-η*‖y‖^2))
  have hMi : Integrable M (volume : Measure E) := (polynomial_gauss_integrable (E:=E) hη).const_mul _
  have hCcont (u : ℝ) (hu : u ∈ S) : Continuous (density g μ u) :=
    (density_contDiff_pos g hg μ (ha.trans_le hu.1)).1.continuous
  have hmeas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (fun y => f y*density g μ u y) (volume : Measure E) :=
    Filter.mem_of_superset hS (fun u hu => (hf.mul (hCcont u hu)).aestronglyMeasurable)
  have hbound (u : ℝ) (hu : u ∈ S) (y : E) :
      ‖f y*density g μ u y‖ ≤ M y ∧ ‖f y*densityVelocity g μ u y‖ ≤ M y := by
    have hc := hd u hu y
    have hPos := ((density_contDiff_pos g hg μ (ha.trans_le hu.1)).2 y).le
    have h1 : B*(C*Real.exp (-η*‖y‖^2)) ≤ M y := by
      unfold M
      nlinarith only [mul_nonneg (show 0 ≤ B*C*Real.exp (-η*‖y‖^2) by positivity) (sq_nonneg ‖y‖)]
    refine ⟨?_,?_⟩
    · rw [norm_mul, Real.norm_of_nonneg hPos]
      exact (mul_le_mul (hfBound y) hc.1 hPos hB).trans h1
    · rw [norm_mul]
      exact (mul_le_mul (hfBound y) hc.2 (norm_nonneg _) hB).trans h1
  have hI : Integrable (fun y => f y*density g μ t y) (volume : Measure E) :=
    hMi.mono' (hf.mul (hCcont t htS)).aestronglyMeasurable (Eventually.of_forall fun y => (hbound t htS y).1)
  have hVm : Measurable (densityVelocity g μ t) := by
    unfold densityVelocity
    have hm : Measurable (fun z : E × E => velocityKernel g t z.1 z.2) := by
      unfold velocityKernel kernel eulerMean; fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hVmeas := (hf.measurable.mul hVm).aestronglyMeasurable (μ:=(volume : Measure E))
  have hdom : ∀ᵐ y ∂(volume : Measure E), ∀ u ∈ S, ‖f y*densityVelocity g μ u y‖ ≤ M y :=
    Eventually.of_forall fun y u hu => (hbound u hu y).2
  have hdiff : ∀ᵐ y ∂(volume : Measure E), ∀ u ∈ S,
      HasDerivAt (fun v => f y*density g μ v y) (f y*densityVelocity g μ u y) u :=
    Eventually.of_forall fun y u hu => (density_hasDerivAt g hg μ hgI (ha.trans_le hu.1) y).const_mul _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hmeas hI hVmeas hdom hMi hdiff).2
  have he : (fun u => ∫ y, f y ∂interpolationLaw g u μ) =ᶠ[𝓝 t]
      (fun u => ∫ y, f y*density g μ u y ∂(volume : Measure E)) := by
    apply Filter.mem_of_superset hS
    intro u hu
    change (∫ y, f y ∂interpolationLaw g u μ) = _
    rw [law_eq_withDensity g hg μ (ha.trans_le hu.1)]
    rw [integral_withDensity_eq_integral_toReal_smul ((hCcont u hu).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ENNReal.toReal_ofReal ((density_contDiff_pos g hg μ (ha.trans_le hu.1)).2 y).le,
      smul_eq_mul,mul_comm]
  exact h.congr_of_eventuallyEq he

/-- The density velocity tested by f is the exact transport work against
the frozen drift plus the conditional Gaussian work. -/
theorem euler_weak_score_identity (g : E → E) (hg : Measurable g) (hg1 : ∀ x, ‖g x‖ ≤ ‖x‖)
    (μ : Measure E) [IsProbabilityMeasure μ] (hgI : Integrable g μ)
    {θ : ℝ} (hθ : 0 < θ) (hM : Integrable (fun x => Real.exp (θ*‖x‖^2)) μ)
    {t : ℝ} (ht : 0 < t) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hfBound : ∀ y, ‖f y‖ ≤ B) (hdf : ∀ y, ‖fderiv ℝ f y‖ ≤ D) :
    let T := fun z : E × E => z.1-t • g z.1+Real.sqrt (2*t) • z.2
    let p := μ.map (eulerMean g t)
    (∫ y, f y*densityVelocity g μ t y ∂(volume : Measure E)) =
      -(∫ z : E × E, fderiv ℝ f (T z) (g z.1) ∂(μ.prod (stdGaussian E))) -
        ∫ y, fderiv ℝ f y (observationLogGradient p (2*t) y) ∂interpolationLaw g t μ := by
  intro T p
  have h := (bounded_test_density_rate g hg hg1 μ hgI hθ hM ht hf.continuous hB hfBound).unique
    (interpolation_test_hasDerivAt g hg hgI ht hf hD hfBound hdf)
  have hT : Measurable T := by unfold T; fun_prop
  have hFD := (hf.continuous_fderiv (by norm_num)).measurable
  have hI₁ : Integrable (fun z : E × E => fderiv ℝ f (T z) (g z.1)) (μ.prod (stdGaussian E)) := by
    refine ((hgI.norm.comp_fst _).const_mul D).mono' (by fun_prop) ?_
    exact Eventually.of_forall fun z => ((fderiv ℝ f (T z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hdf (T z)) (norm_nonneg _))
  have hIg : Integrable (fun z : E => z) (stdGaussian E) := IsGaussian.integrable_id
  have hI₂ : Integrable (fun z : E × E => fderiv ℝ f (T z) ((Real.sqrt (2*t))⁻¹ • z.2))
      (μ.prod (stdGaussian E)) := by
    refine ((hIg.norm.comp_snd μ).const_mul (D*(Real.sqrt (2*t))⁻¹)).mono' (by fun_prop) ?_
    refine Eventually.of_forall fun z => ((fderiv ℝ f (T z)).le_opNorm _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdf (T z)) (by positivity)
  have hfun (z : E × E) :
      fderiv ℝ f (T z) (-g z.1+(Real.sqrt (2*t))⁻¹ • z.2) =
        -(fderiv ℝ f (T z) (g z.1)) + fderiv ℝ f (T z) ((Real.sqrt (2*t))⁻¹ • z.2) := by
    rw [map_add,map_neg]
  change _ = ∫ z : E × E, fderiv ℝ f (T z) (-g z.1 + (Real.sqrt (2*t))⁻¹ • z.2)
    ∂μ.prod (stdGaussian E) at h
  simp_rw [hfun] at h
  have hsum := integral_add hI₁.neg hI₂
  simp only [Pi.neg_apply,integral_neg] at hsum
  rw [hsum] at h
  rw [h]
  rw [sub_eq_add_neg]
  congr 1
  let M₀ := eulerMean g t
  have hM₀ : Measurable M₀ := by unfold M₀ eulerMean; fun_prop
  have hp : IsProbabilityMeasure p :=
    (Measure.isProbabilityMeasure_map_iff hM₀.aemeasurable).mpr inferInstance
  have hpM : p.prod (stdGaussian E) =
      (μ.prod (stdGaussian E)).map (Prod.map M₀ id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ (stdGaussian E) hM₀ measurable_id
  have hr := gaussian_noise_work p (by positivity : 0 < 2*t) hFD hD hdf
  rw [hpM,integral_map (hM₀.prodMap measurable_id).aemeasurable (by fun_prop)] at hr
  have hLaw : HeatTail.heatLaw p (2*t) = interpolationLaw g t μ := by
    unfold HeatTail.heatLaw
    rw [HeatEquation.gaussian_observation_density p (by positivity),law_eq_withDensity g hg μ ht]
    congr 1
    funext y
    rw [density_eq_heat g hg]
  rw [hLaw] at hr
  exact hr


omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
/-- A single family of expanding smooth cutoffs, with gradient tending
to zero, used for all three terms of the entropy test. -/
theorem exists_cutoff_family : ∃ (χ : ℕ → E → ℝ) (C : ℝ),
    0 ≤ C ∧ (∀ n, ContDiff ℝ 1 (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
    (∀ n x, ‖χ n x‖ ≤ 1) ∧ (∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ C/((n:ℝ)+1)) ∧
    (∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) := by
  let b : ContDiffBump (0 : E) := ⟨1,2,zero_lt_one,by norm_num⟩
  let s := fun n : ℕ => 1/((n:ℝ)+1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hs₀ : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let χ := fun n : ℕ => fun x : E => b (s n • x)
  have hc (n : ℕ) : ContDiff ℝ 1 (χ n) := b.contDiff.comp (contDiff_const.smul contDiff_id)
  have hcc (n : ℕ) : HasCompactSupport (χ n) := b.hasCompactSupport.comp_smul (hs n).ne'
  obtain ⟨C,hC⟩ := (b.contDiff (n:=1)).lipschitzWith_of_hasCompactSupport b.hasCompactSupport one_ne_zero
  let k : ℕ → ℝ≥0 := fun n => ⟨s n,(hs n).le⟩
  have hχLip (n : ℕ) : LipschitzWith (C*k n) (χ n) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_mul]
    have hh := hC.norm_sub_le (s n • x) (s n • y)
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hs n).le] at hh
    change ‖b (s n • x)-b (s n • y)‖ ≤ ((C:ℝ)*s n)*‖x-y‖
    simpa only [mul_assoc] using hh
  refine ⟨χ,C,C.coe_nonneg,hc,hcc,?_,?_,?_⟩
  · intro n x
    rw [Real.norm_of_nonneg (b.nonneg' _)]
    exact b.le_one
  · intro n x
    have h := norm_fderiv_le_of_lipschitz ℝ (hχLip n) (x₀:=x)
    change ‖fderiv ℝ (χ n) x‖ ≤ (C:ℝ)*s n at h
    simpa only [s,mul_one_div] using h
  · intro x
    have h := b.continuous.continuousAt.tendsto.comp (hs₀.smul (tendsto_const_nhds (x:=x)))
    have hb : b (0:E) = 1 := b.one_of_mem_closedBall (by simp [b])
    simpa only [Function.comp_def,χ,zero_smul,hb] using h

omit [CompleteSpace E] in
/-- Tail removal for a derivative work term with a measurable read
and velocity. Both hypotheses are exactly L¹ products; a bounded
full-space score or derivative is not required. -/
theorem cutoff_work_limit {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    {U V : X → E} (hU : Measurable U) (hV : Measurable V)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψV : Integrable (fun x => ‖ψ (U x)‖*‖V x‖) ρ)
    (hdψV : Integrable (fun x => ‖fderiv ℝ ψ (U x)‖*‖V x‖) ρ)
    {χ : ℕ → E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, ContDiff ℝ 1 (χ n)) (hb : ∀ n x, ‖χ n x‖ ≤ 1)
    (hd : ∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ C/((n:ℝ)+1))
    (hχ : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, fderiv ℝ (χ n*ψ) (U x) (V x) ∂ρ) atTop
      (𝓝 (∫ x, fderiv ℝ ψ (U x) (V x) ∂ρ)) := by
  let J := fun x => fderiv ℝ ψ (U x) (V x)
  let W := fun n x => fderiv ℝ (χ n*ψ) (U x) (V x)
  have he (n : ℕ) (x : X) : W n x =
      χ n (U x)*J x+ψ (U x)*(fderiv ℝ (χ n) (U x) (V x)) := by
    have h := (((hc n).differentiable (by norm_num) (U x)).hasFDerivAt.mul
      ((hψ.differentiable (by norm_num) (U x)).hasFDerivAt)).fderiv
    unfold W J
    rw [h]
    simp only [add_apply,smul_apply,smul_eq_mul]
  have hDb (n : ℕ) (x : E) : ‖fderiv ℝ (χ n) x‖ ≤ C := by
    refine (hd n x).trans ((div_le_iff₀ (by positivity)).2 ?_)
    nlinarith only [mul_nonneg hC (Nat.cast_nonneg n)]
  let M := fun x => ‖fderiv ℝ ψ (U x)‖*‖V x‖+C*(‖ψ (U x)‖*‖V x‖)
  have hMi : Integrable M ρ := hdψV.add (hψV.const_mul C)
  change Tendsto (fun n => ∫ x, W n x ∂ρ) atTop (𝓝 (∫ x, J x ∂ρ))
  refine tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hMi ?_
  · refine Eventually.of_forall fun n => ?_
    have hdif : Continuous (fderiv ℝ (χ n*ψ)) := ((hc n).mul hψ).continuous_fderiv (by norm_num)
    exact ((isBoundedBilinearMap_apply (𝕜:=ℝ) (F:=ℝ)).continuous.measurable.comp
      ((hdif.measurable.comp hU).prodMk hV)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun x => ?_
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have h1 : ‖χ n (U x)‖*‖J x‖ ≤ ‖fderiv ℝ ψ (U x)‖*‖V x‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) (hb _ _)).trans ((fderiv ℝ ψ (U x)).le_opNorm _)
    have h2 : ‖ψ (U x)‖*‖fderiv ℝ (χ n) (U x) (V x)‖ ≤ C*(‖ψ (U x)‖*‖V x‖) := by
      have hh := ((fderiv ℝ (χ n) (U x)).le_opNorm (V x)).trans
        (mul_le_mul_of_nonneg_right (hDb _ _) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)
    exact add_le_add h1 h2
  · refine Eventually.of_forall fun x => ?_
    simp_rw [he]
    have hzero : Tendsto (fun n => fderiv ℝ (χ n) (U x) (V x)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        ((fderiv ℝ (χ n) (U x)).le_opNorm (V x)).trans
          (mul_le_mul_of_nonneg_right (hd n (U x)) (norm_nonneg _)))
      have hs : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_one_div, mul_zero, zero_mul] using (hs.const_mul C).mul_const ‖V x‖
    simpa only [one_mul,mul_zero,add_zero] using ((hχ (U x)).mul_const (J x)).add
      (hzero.const_mul (ψ (U x)))


/-- Tail removal for the genuine positive-time score work. Its
integrability hypotheses are explicit L¹ products, so this bridge
does not presume a pointwise global score bound. -/
theorem euler_score_identity_integrable (g : E → E) (hg : Measurable g) (hg1 : ∀ x, ‖g x‖ ≤ ‖x‖)
    (μ : Measure E) [IsProbabilityMeasure μ] (hgI : Integrable g μ)
    {θ : ℝ} (hθ : 0 < θ) (hM : Integrable (fun x => Real.exp (θ*‖x‖^2)) μ)
    {t : ℝ} (ht : 0 < t) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    let T := fun z : E×E => z.1-t • g z.1+Real.sqrt (2*t) • z.2
    let P := interpolationLaw g t μ
    let S := observationLogGradient (μ.map (eulerMean g t)) (2*t)
    Integrable (fun y => ψ y*densityVelocity g μ t y) (volume : Measure E) →
    Integrable (fun z => ‖ψ (T z)‖*‖g z.1‖) (μ.prod (stdGaussian E)) →
    Integrable (fun z => ‖fderiv ℝ ψ (T z)‖*‖g z.1‖) (μ.prod (stdGaussian E)) →
    Integrable (fun y => ‖ψ y‖*‖S y‖) P →
    Integrable (fun y => ‖fderiv ℝ ψ y‖*‖S y‖) P →
    (∫ y, ψ y*densityVelocity g μ t y ∂(volume : Measure E)) =
      -(∫ z, fderiv ℝ ψ (T z) (g z.1) ∂μ.prod (stdGaussian E)) -
        ∫ y, fderiv ℝ ψ y (S y) ∂P := by
  intro T P S hψv hψg hdψg hψS hdψS
  obtain ⟨χ,C,hC,hc,hcc,hb,hd,hχ⟩ := exists_cutoff_family (E:=E)
  let W := fun n => χ n*ψ
  have hWc (n : ℕ) : ContDiff ℝ 1 (W n) := (hc n).mul hψ
  have hWS (n : ℕ) : HasCompactSupport (W n) := (hcc n).mul_right
  have hT : Measurable T := by unfold T; fun_prop
  have hS : Measurable S := by
    let p := μ.map (eulerMean g t)
    have hu : 0 < 2*t := by positivity
    have hm : Measurable (eulerMean g t) := by unfold eulerMean; fun_prop
    have hp : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    obtain ⟨hp2,hpp⟩ := HeatEquation.gaussian_density_contDiff_pos p hu
    have hs : ContDiff ℝ 2 (fun y => Real.log (HeatEquation.density p (2*t) y)) :=
      hp2.log (fun y => (hpp y).ne')
    have hcont := hs.continuous_fderiv (by norm_num : (2:WithTop ℕ∞) ≠ 0)
    exact ((toDual ℝ E).symm.continuous.comp hcont).measurable
  have hId (n : ℕ) : (∫ y, W n y*densityVelocity g μ t y ∂(volume : Measure E)) =
      -(∫ z, fderiv ℝ (W n) (T z) (g z.1) ∂μ.prod (stdGaussian E)) -
        ∫ y, fderiv ℝ (W n) y (S y) ∂P := by
    obtain ⟨D,hD⟩ := (hWc n).lipschitzWith_of_hasCompactSupport (hWS n) one_ne_zero
    have hDb (y : E) : ‖fderiv ℝ (W n) y‖ ≤ (D:ℝ) := norm_fderiv_le_of_lipschitz ℝ hD
    obtain ⟨B,hB⟩ := (hWS n).bddAbove_image (f:=fun y => ‖W n y‖) ((hWc n).continuous.norm.continuousOn)
    have hWb (y : E) : ‖W n y‖ ≤ max 0 B := by
      by_cases hy : y ∈ tsupport (W n)
      · exact (hB (mem_image_of_mem _ hy)).trans (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hy,norm_zero]
        exact le_max_left _ _
    exact euler_weak_score_identity g hg hg1 μ hgI hθ hM ht (hWc n) (le_max_left _ _) D.coe_nonneg hWb hDb
  have hWlim : Tendsto (fun n => ∫ y, W n y*densityVelocity g μ t y ∂(volume : Measure E))
      atTop (𝓝 (∫ y, ψ y*densityVelocity g μ t y ∂(volume : Measure E))) := by
    have hVm : Measurable (densityVelocity g μ t) := by
      unfold densityVelocity
      have hm : Measurable (fun z : E × E => velocityKernel g t z.1 z.2) := by
        unfold velocityKernel kernel eulerMean
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => ‖ψ y*densityVelocity g μ t y‖) ?_ ?_ hψv.norm ?_
    · exact Eventually.of_forall fun n =>
        ((hWc n).continuous.measurable.mul hVm).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun y => ?_
      change ‖χ n y*ψ y*densityVelocity g μ t y‖ ≤ _
      rw [mul_assoc,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n y)
    · refine Eventually.of_forall fun y => ?_
      change Tendsto (fun n => χ n y*ψ y*densityVelocity g μ t y) atTop
        (𝓝 (ψ y*densityVelocity g μ t y))
      simpa only [one_mul] using ((hχ y).mul_const (ψ y)).mul_const (densityVelocity g μ t y)
  have hGl := cutoff_work_limit (μ.prod (stdGaussian E)) hT (hg.comp measurable_fst) hψ
    hψg hdψg hC hc hb hd hχ
  have hSl := cutoff_work_limit P measurable_id hS hψ hψS hdψS hC hc hb hd hχ
  have hR := hGl.neg.sub hSl
  exact tendsto_nhds_unique hWlim (hR.congr' (Eventually.of_forall fun n => (hId n).symm))


omit [CompleteSpace E] in
/-- Every polynomial test of quadratic growth is in L² of the genuine
positive-time law, and is L¹ against the signed density velocity.
This discharges the logarithm factors in the cutoff argument. -/
theorem quadratic_test_integrability (g : E → E) (hg : Measurable g) (hg1 : ∀ x, ‖g x‖ ≤ ‖x‖)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) (hM : Integrable (fun x => Real.exp (θ*‖x‖^2)) μ)
    {t : ℝ} (ht : 0 < t) {ψ : E → ℝ} (hψ : Continuous ψ)
    {B : ℝ} (hB : 0 ≤ B) (hψb : ∀ y, ‖ψ y‖ ≤ B*(1+‖y‖^2)) :
    MemLp ψ 2 (interpolationLaw g t μ) ∧
    Integrable (fun y => ψ y*densityVelocity g μ t y) (volume : Measure E) := by
  obtain ⟨C,η,hC,hη,hE⟩ := density_velocity_gauss_envelope g hg hg1 μ hθ hM ht (le_rfl : t ≤ t)
  have hts : t ∈ Icc t t := ⟨le_rfl,le_rfl⟩
  let P := interpolationLaw g t μ
  let p := density g μ t
  have ⟨hpc,hpp⟩ := density_contDiff_pos g hg μ ht
  have hVm : Measurable (densityVelocity g μ t) := by
    unfold densityVelocity
    have hm : Measurable (fun z : E × E => velocityKernel g t z.1 z.2) := by
      unfold velocityKernel kernel eulerMean
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨?_,?_⟩
  · apply (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mpr
    have h2 : Integrable (fun y : E => (1+‖y‖^2)^2*Real.exp (-η*‖y‖^2))
        (volume : Measure E) := by
      have h1 := (polynomial_gauss_integrable (E:=E) (show 0 < η/2 by positivity)).const_mul (1+2/η)
      refine h1.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
      let r := ‖y‖
      let e := Real.exp (-(η/2)*r^2)
      have he : Real.exp (-η*r^2) = e*e := by
        unfold e; rw [← Real.exp_add]; congr 1; ring
      have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
      have hr : e*r^2 ≤ 2/η := by
        let q := η/2*r^2
        have hq : q ≤ Real.exp q := by linarith only [Real.add_one_le_exp q]
        have h := mul_le_mul_of_nonneg_left hq (show 0 ≤ e by unfold e; positivity)
        have he' : e*Real.exp q = 1 := by rw [← Real.exp_add]; simp [q]
        rw [he'] at h
        dsimp only [q] at h
        exact (le_div_iff₀ hη).2 (by nlinarith only [h])
      rw [Real.norm_of_nonneg (by positivity)]
      change (1+r^2)^2*Real.exp (-η*r^2) ≤ (1+2/η)*((1+r^2)*e)
      rw [he]
      have hh : (1+r^2)*e ≤ 1+2/η := by nlinarith only [he1,hr]
      have hl := mul_le_mul_of_nonneg_right hh (show 0 ≤ (1+r^2)*e by unfold e; positivity)
      nlinarith only [hl]
    have h3 := h2.const_mul (C*B^2)
    change Integrable _ (interpolationLaw g t μ)
    rw [law_eq_withDensity g hg μ ht]
    rw [integrable_withDensity_iff (hpc.continuous.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (show 0 ≤ density g μ t _ from (hpp _).le)]
    refine h3.mono' ((hψ.norm.pow 2).measurable.mul hpc.continuous.measurable).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpp y).le)]
    have he := pow_le_pow_left₀ (norm_nonneg _) (hψb y) 2
    exact (mul_le_mul he (hE t hts y).1 (hpp y).le (sq_nonneg _)).trans_eq (by ring)
  · have h := (polynomial_gauss_integrable (E:=E) hη).const_mul (B*C)
    refine h.mono' (hψ.measurable.mul hVm).aestronglyMeasurable ?_
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact (mul_le_mul (hψb y) (hE t hts y).2 (norm_nonneg _) (by positivity)).trans_eq (by ring)


open ColdStartV13.GibbsCurvature ColdStartV13.RelativeDeBruijn

/-- Positive-time entropy dissipation for the genuine frozen gradient,
with the exact Fisher term and microscopic drift work. The available
Gaussian moment and Moreau quadratic upper bound discharge all
integrability requirements of the cutoff limit. -/
theorem euler_entropy_dissipation {W : E → ℝ} (hW : ContDiff ℝ 1 W)
    (hW0 : ∀ y, 0 ≤ W y) (hWq : ∀ y, W y ≤ ‖y‖^2/2)
    (hWI : Integrable (fun y => Real.exp (-W y)) (volume : Measure E))
    (hG1 : ∀ y, ‖gradient W y‖ ≤ ‖y‖)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) (hM : Integrable (fun x => Real.exp (θ*‖x‖^2)) μ)
    {t : ℝ} (ht : 0 < t) (hX : MemLp (fun x : E => x) 2 μ) :
    let g := gradient W
    let T := fun z : E×E => z.1-t • g z.1+Real.sqrt (2*t) • z.2
    let P := interpolationLaw g t μ
    let ell := relativeLogLikelihood g μ t W
    let I := ∫ y, ‖fderiv ℝ ell y‖^2 ∂P
    HasDerivAt (fun u => (InformationTheory.klDiv (interpolationLaw g u μ) (gibbs W)).toReal)
      (-I+∫ z, fderiv ℝ ell (T z) (g (T z)-g z.1) ∂μ.prod (stdGaussian E)) t := by
  intro g T P ell I
  let μZ := μ.prod (stdGaussian E)
  let p := density g μ t
  let Z := partition W
  let q := fun y => Real.exp (-W y)/Z
  let ψ := logRatio p q
  let S := observationLogGradient (μ.map (eulerMean g t)) (2*t)
  have hZ : 0 < Z := partition_pos hW.continuous hWI
  have hQeq : densityLaw volume q = gibbs W := rfl
  have hgC : Continuous g := (toDual ℝ E).symm.continuous.comp (hW.continuous_fderiv (by norm_num))
  have hg := hgC.measurable
  have hT : Measurable T := by unfold T; fun_prop
  have hG2 : MemLp g 2 μ :=
    hX.norm.mono' hg.aestronglyMeasurable (Eventually.of_forall hG1)
  have hGZ : MemLp (fun z : E×E => g z.1) 2 μZ := hG2.comp_fst _
  have hTeq : P = μZ.map T := interpolationLaw_eq_map g hg t
  have hK := lmcStep_markov g hg t
  have hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (lmcStep g t ∘ₘ μ))
  have hT2 : MemLp T 2 μZ := by
    unfold T
    exact ((hX.comp_fst _).sub (hGZ.const_smul t)).add ((IsGaussian.memLp_two_fun_id (μ:=stdGaussian E)).comp_snd μ |>.const_smul (Real.sqrt (2*t)))
  have hY2 : MemLp (fun y : E => y) 2 P := by
    rw [hTeq]
    exact (memLp_map_measure_iff (by fun_prop) hT.aemeasurable).2 hT2
  have hGm : MemLp g 2 P := hY2.norm.mono' hg.aestronglyMeasurable (Eventually.of_forall hG1)
  have hGT : MemLp (fun z => g (T z)) 2 μZ := by
    rw [hTeq] at hGm
    exact (memLp_map_measure_iff hg.aestronglyMeasurable hT.aemeasurable).1 hGm
  have hWD : Integrable (fun y => ‖fderiv ℝ W y‖^2) P := by
    have h := (memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable).mp hGm
    have he (y : E) : ‖fderiv ℝ W y‖ = ‖g y‖ := by
      rw [← toDual_gradient, (toDual ℝ E).norm_map]
    simpa only [he] using h
  have hRI := euler_relative_score_sq_integrable g hg μ ht hW hWD
  have hSI := euler_score_sq_integrable g hg μ ht
  have ⟨hpc,hpp⟩ := density_contDiff_pos g hg μ ht
  have hpl : ContDiff ℝ 1 (fun y => Real.log (p y)) :=
    (hpc.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).log (fun y => (hpp y).ne')
  have hS : S = gradient (fun y => Real.log (p y)) := by
    unfold S observationLogGradient
    rw [show p = HeatEquation.density (μ.map (eulerMean g t)) (2*t) from funext (density_eq_heat g hg μ t)]
  have hS2 : MemLp S 2 P := by
    have hscont : Continuous S := by
      rw [hS]
      exact (toDual ℝ E).symm.continuous.comp (hpl.continuous_fderiv (by norm_num))
    apply (memLp_two_iff_integrable_sq_norm hscont.aestronglyMeasurable).mpr
    have he (y : E) : ‖S y‖ = ‖fderiv ℝ (fun y => Real.log (p y)) y‖ := by
      rw [hS, ← toDual_gradient, (toDual ℝ E).norm_map]
    simpa only [he] using hSI
  have hq : Continuous q := by unfold q; fun_prop
  have hqp (y : E) : 0 < q y := div_pos (Real.exp_pos _) hZ
  have hqI : Integrable q (volume : Measure E) := hWI.div_const _
  have hqlog (y : E) : Real.log (q y) = -W y-Real.log Z := by
    unfold q
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne',Real.log_exp]
  let B := 1+|Real.log Z|
  have hB : 0 ≤ B := by unfold B; positivity
  have hqB (y : E) : |Real.log (q y)| ≤ B*(1+‖y‖^2) := by
    rw [hqlog]
    have hbound := (abs_sub (-W y) (Real.log Z)).trans (by
      rw [abs_neg, abs_of_nonneg (hW0 y)])
    refine hbound.trans ?_
    unfold B
    nlinarith only [hWq y,mul_nonneg (abs_nonneg (Real.log Z)) (sq_nonneg ‖y‖),sq_nonneg ‖y‖]
  have hKL := (euler_kl_hasDerivAt g hg hG1 μ (hG2.integrable (by norm_num)) hθ hM hq hqp hqI hB hqB ht).2
  rw [hQeq] at hKL
  have hψeq : ψ = ell+fun _ => Real.log Z := by
    funext y
    simp only [ψ,ell,logRatio,relativeLogLikelihood,hqlog,Pi.add_apply,p]
    ring
  have hψD : fderiv ℝ ψ = fderiv ℝ ell := by
    funext y
    rw [hψeq]
    change fderiv ℝ (fun y => ell y+Real.log Z) y = _
    rw [fderiv_add_const]
  have hψC : ContDiff ℝ 1 ψ := by
    rw [hψeq]
    exact (hpl.add hW).add contDiff_const
  obtain ⟨B',hB',hpB⟩ := log_density_quadratic_on g hg hG1 μ ht (le_rfl : t ≤ t)
  have hψb (y : E) : ‖ψ y‖ ≤ (B'+B)*(1+‖y‖^2) := by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (hpB t ⟨le_rfl,le_rfl⟩ y) (hqB y)).trans_eq (by ring))
  have ⟨hψ2,hψv⟩ := quadratic_test_integrability g hg hG1 μ hθ hM ht hψC.continuous
    (add_nonneg hB' hB) hψb
  have hDC : Continuous (fderiv ℝ ψ) := hψC.continuous_fderiv (by norm_num)
  have hD2 : MemLp (fderiv ℝ ψ) 2 P :=
    (memLp_two_iff_integrable_sq_norm hDC.aestronglyMeasurable).2 (by simpa only [hψD] using hRI)
  have hψT : MemLp (fun z => ψ (T z)) 2 μZ := by
    change MemLp ψ 2 P at hψ2
    rw [hTeq] at hψ2
    exact (memLp_map_measure_iff hψC.continuous.aestronglyMeasurable hT.aemeasurable).1 hψ2
  have hDT : MemLp (fun z => fderiv ℝ ψ (T z)) 2 μZ := by
    rw [hTeq] at hD2
    exact (memLp_map_measure_iff hDC.aestronglyMeasurable hT.aemeasurable).1 hD2
  have hid := euler_score_identity_integrable g hg hG1 μ (hG2.integrable (by norm_num)) hθ hM ht
    hψC hψv (hψT.norm.integrable_mul hGZ.norm) (hDT.norm.integrable_mul hGZ.norm)
    (hψ2.norm.integrable_mul hS2.norm) (hD2.norm.integrable_mul hS2.norm)
  have hII : (∫ y, fderiv ℝ ψ y (g y+S y) ∂P) = I := by
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have he : fderiv ℝ ψ y = (toDual ℝ E) (g y+S y) := by
      unfold g
      rw [hS, map_add,toDual_gradient,toDual_gradient,hψD]
      unfold ell relativeLogLikelihood
      change fderiv ℝ ((fun y => Real.log (p y)) + W) y = _
      rw [fderiv_add (hpl.differentiable (by norm_num) y) (hW.differentiable (by norm_num) y)]
      exact add_comm _ _
    have hf : fderiv ℝ ell y = (toDual ℝ E) (g y+S y) := by simpa only [hψD] using he
    change fderiv ℝ ψ y (g y+S y) = ‖fderiv ℝ ell y‖ ^ 2
    rw [he,hf,(toDual ℝ E).norm_map]
    exact real_inner_self_eq_norm_sq _
  have happly {X : Type _} [MeasurableSpace X] {ρ : Measure X} {a : X → E →L[ℝ] ℝ}
      {b : X → E} (ha : AEStronglyMeasurable a ρ) (hb : AEStronglyMeasurable b ρ)
      (hi : Integrable (fun x => ‖a x‖*‖b x‖) ρ) : Integrable (fun x => a x (b x)) ρ :=
    hi.mono' (((isBoundedBilinearMap_apply (𝕜:=ℝ) (F:=ℝ)).continuous).comp_aestronglyMeasurable
      (ha.prodMk hb)) (Eventually.of_forall fun x => (a x).le_opNorm (b x))
  have hDg := happly (X:=E) (ρ:=P) (a:=fderiv ℝ ψ) (b:=g) hD2.aestronglyMeasurable hGm.aestronglyMeasurable (hD2.norm.integrable_mul hGm.norm)
  have hDS := happly (X:=E) (ρ:=P) (a:=fderiv ℝ ψ) (b:=S) hD2.aestronglyMeasurable hS2.aestronglyMeasurable (hD2.norm.integrable_mul hS2.norm)
  have hDX := happly (X:=E×E) (ρ:=μZ) (a:=fun z => fderiv ℝ ψ (T z)) (b:=fun z => g z.1) hDT.aestronglyMeasurable hGZ.aestronglyMeasurable (hDT.norm.integrable_mul hGZ.norm)
  have hDY := happly (X:=E×E) (ρ:=μZ) (a:=fun z => fderiv ℝ ψ (T z)) (b:=fun z => g (T z)) hDT.aestronglyMeasurable hGT.aestronglyMeasurable (hDT.norm.integrable_mul hGT.norm)
  simp_rw [map_add] at hII
  rw [integral_add hDg hDS] at hII
  have hmap : (∫ y, fderiv ℝ ψ y (g y) ∂P) = ∫ z, fderiv ℝ ψ (T z) (g (T z)) ∂μZ := by
    rw [hTeq]
    exact integral_map hT.aemeasurable (by fun_prop)
  have hsplit : (∫ z, fderiv ℝ ψ (T z) (g (T z)-g z.1) ∂μZ) =
      (∫ z, fderiv ℝ ψ (T z) (g (T z)) ∂μZ)-(∫ z, fderiv ℝ ψ (T z) (g z.1) ∂μZ) := by
    simp_rw [map_sub]
    exact integral_sub hDY hDX
  have hfinal : (∫ y, densityVelocity g μ t y*ψ y) =
      -I+(∫ z, fderiv ℝ ell (T z) (g (T z)-g z.1) ∂μZ) := by
    rw [show fderiv ℝ ell = fderiv ℝ ψ from hψD.symm,hsplit]
    simp_rw [mul_comm (densityVelocity g μ t _)] 
    change _ = _ at hid
    linarith only [hid,hII,hmap]
  convert hKL using 1
  exact hfinal.symm


end
end ColdStartV13.EulerEntropyDissipation
