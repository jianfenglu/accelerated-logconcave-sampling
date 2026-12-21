import ColdStartV13.ObservationLaw
import Mathlib.Tactic.LinearCombination

open MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianPosterior
open ColdStartV13.Reuse.Samplinglib.RadonNikodym
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open scoped ENNReal ProbabilityTheory

namespace ColdStartV13.GaussianObservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar-channel Gaussian regression in arbitrary finite dimensional real
inner product coordinates. `1-g²=s²` is the noise variance. -/
theorem completeSquare (r g s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hvar : s^2 + g^2 = 1) (t z : E) :
    -‖t‖^2/(2*r^2) - ‖z-(g/r) • t‖^2/(2*s^2) =
      -‖z‖^2/2 - ‖t-(r*g) • z‖^2/(2*(r*s)^2) := by
  rw [norm_sub_sq_real z, norm_sub_sq_real t]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  rw [real_inner_comm z t]
  field_simp
  ring_nf
  linear_combination (r^2*‖z‖^2-‖t‖^2)*hvar

private theorem prefactor_zeroScale (r : ℝ) (hr : 0 < r) :
    GaussianPosterior.prefactor E r =
      (GaussianPosterior.prefactor E 1) / r ^ Module.finrank ℝ E := by
  unfold GaussianPosterior.prefactor
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hr.le]
  simp only [one_pow, mul_one, mul_inv, mul_pow, inv_pow, div_eq_mul_inv]

theorem prefactor_factorization (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    GaussianPosterior.prefactor E s * GaussianPosterior.prefactor E r =
      GaussianPosterior.prefactor E 1 * GaussianPosterior.prefactor E (r*s) := by
  rw [prefactor_zeroScale s hs, prefactor_zeroScale r hr,
    prefactor_zeroScale (r*s) (mul_pos hr hs), mul_pow]
  field_simp

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

noncomputable def channelMean (x : E) (r g : ℝ) (u : E) : E :=
  (g/r) • (u-x)

/-- Start with a draw from the original posterior and independent standard
Gaussian noise. The resulting joint law is in (observation, latent) order. -/
noncomputable def linearObservationJoint (μ : Measure E)
    (x : E) (r g s : ℝ) : Measure (E × E) :=
  ((GaussianConvolution.posterior μ r x).prod (stdGaussian E)).map
    (fun p => (channelMean x r g p.1 + s • p.2, p.1))

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
private def shiftSwap (f : E → E) (hf : Measurable f)
    [MeasurableAdd₂ E] [MeasurableSub₂ E] : E × E ≃ᵐ E × E where
  toFun p := (f p.1 + p.2, p.1)
  invFun p := (p.2, p.1 - f p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : E × E => (f p.1 + p.2, p.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : E × E => (p.2, p.1 - f p.2))
    fun_prop

/-- Exact joint density before completing the square. The affine shear
translates each Lebesgue fibre, including when the gain is zero. -/
theorem linearObservationJoint_density (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) (r g : ℝ) {s : ℝ} (hs : 0 < s) :
    linearObservationJoint μ x r g s =
      ((volume : Measure E).prod μ).withDensity (fun p =>
        posteriorDensity μ r x p.2 * ENNReal.ofReal
          (prefactor E s * weight s 0 (p.1 - channelMean x r g p.2))) := by
  let f := channelMean x r g
  have hf : Measurable f := by unfold f channelMean; fun_prop
  let S : E × E ≃ᵐ E × E := shiftSwap f hf
  have hpres₀ : MeasurePreserving (fun p : E × E => (p.1, f p.1 + p.2))
      (μ.prod (volume : Measure E)) (μ.prod volume) := by
    refine MeasurePreserving.skew_product (g := fun u v => f u + v) (MeasurePreserving.id μ) (by fun_prop) ?_
    exact Filter.Eventually.of_forall (fun u => Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure E)) (f u))
  have hpres : MeasurePreserving S (μ.prod (volume : Measure E)) (volume.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := volume)).comp hpres₀
  let post := GaussianConvolution.posterior μ r x
  have hpost : post = μ.withDensity (posteriorDensity μ r x) := rfl
  have : SFinite post := by rw [hpost]; infer_instance
  let scale : E → E := fun z => s • z
  have hscale : Measurable scale := by unfold scale; fun_prop
  have hmap : linearObservationJoint μ x r g s =
      (post.prod ((stdGaussian E).map scale)).map S := by
    have hprod := Measure.map_prod_map post (stdGaussian E) measurable_id hscale
    rw [Measure.map_id] at hprod
    rw [hprod, Measure.map_map S.measurable (by fun_prop)]
    rfl
  have hnoise := map_sqrt_smul_stdGaussian_eq_withDensity (E := E) (s^2) (sq_pos_of_pos hs)
  rw [Real.sqrt_sq hs.le] at hnoise
  have hm : Measurable (posteriorDensity μ r x) := by
    unfold posteriorDensity weight
    fun_prop
  have hmnoise : Measurable (fun z : E =>
      ENNReal.ofReal (prefactor E s * Real.exp (-‖z‖^2/(2*s^2)))) := by fun_prop
  change (stdGaussian E).map scale = (volume : Measure E).withDensity
    (fun z => ENNReal.ofReal (prefactor E s * Real.exp (-‖z‖^2/(2*s^2)))) at hnoise
  rw [hmap, hpost, hnoise, prod_withDensity hm hmnoise,
    measurableEquiv_map_withDensity S _ (by fun_prop), hpres.map_eq]
  congr 1
  funext p
  change posteriorDensity μ r x p.2 * ENNReal.ofReal
      (prefactor E s * Real.exp (-‖p.1 - f p.2‖^2/(2*s^2))) = _
  rw [weight, sub_zero]

noncomputable def shiftedCenter (x : E) (r g : ℝ) (z : E) : E :=
  x + (r*g) • z

noncomputable def likelihoodRatio (μ : Measure E) (x : E) (r g s : ℝ) (z : E) : ℝ≥0∞ :=
  ENNReal.ofReal ((prefactor E (r*s) * normalizer μ (r*s) (shiftedCenter x r g z)) /
    (prefactor E r * normalizer μ r x))

private theorem measurable_normalizer (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) :
    Measurable (normalizer μ r) := by
  have h : Measurable (fun p : E × E => weight r p.1 p.2) := by unfold weight; fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem pos_normalizer (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) (x : E) :
    0 < normalizer μ r x := by
  have hm : Measurable (weight r x) := by unfold weight; fun_prop
  have hi := Integrable.of_bound (μ := μ) hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => show ‖weight r x u‖ ≤ 1 from by
      unfold weight
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))
  exact integral_exp_pos hi

private theorem measurable_ratio (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) (r g s : ℝ) : Measurable (likelihoodRatio μ x r g s) := by
  have h := measurable_normalizer μ (r*s)
  unfold likelihoodRatio shiftedCenter
  fun_prop

noncomputable def shiftedPosteriorKernel (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) (r g s : ℝ) : Kernel E E :=
  (posteriorKernel μ (r*s)).comap (shiftedCenter x r g) (by unfold shiftedCenter; fun_prop)

theorem shiftedPosteriorKernel_apply (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) (r g s : ℝ) (z : E) :
    shiftedPosteriorKernel μ x r g s z =
      GaussianConvolution.posterior μ (r*s) (shiftedCenter x r g z) := by
  rw [shiftedPosteriorKernel, Kernel.comap_apply, posteriorKernel_apply]

theorem shiftedPosteriorKernel_markov (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (g : ℝ) {s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IsMarkovKernel (shiftedPosteriorKernel μ x r g s) := by
  have : IsMarkovKernel (posteriorKernel μ (r*s)) := posteriorKernel_markov μ (mul_pos hr hs)
  unfold shiftedPosteriorKernel
  infer_instance

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem weight_prod (x u z : E) (r g s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hvar : s^2 + g^2 = 1) :
    weight r x u * weight s 0 (z - channelMean x r g u) =
      weight 1 0 z * weight (r*s) (shiftedCenter x r g z) u := by
  unfold weight channelMean shiftedCenter
  simp only [sub_zero, one_pow, mul_one, sub_add_eq_sub_sub]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simpa only [neg_div, sub_eq_add_neg] using completeSquare r g s hr hs hvar (u-x) z

omit [FiniteDimensional ℝ E] in
private theorem density_factorizes (μ : Measure E) [IsProbabilityMeasure μ]
    (x u z : E) (r g s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hvar : s^2 + g^2 = 1) :
    posteriorDensity μ r x u * ENNReal.ofReal (prefactor E s * weight s 0 (z-channelMean x r g u)) =
      (ENNReal.ofReal (prefactor E 1 * weight 1 0 z) * likelihoodRatio μ x r g s z) *
        posteriorDensity μ (r*s) (shiftedCenter x r g z) u := by
  let c := shiftedCenter x r g z
  let C := prefactor E r
  let Z := normalizer μ r x
  let C' := prefactor E (r*s)
  let Z' := normalizer μ (r*s) c
  have hC : 0 < C := by unfold C prefactor; positivity
  have hC' : 0 < C' := by unfold C' prefactor; positivity
  have h1 : 0 < prefactor E 1 := by unfold prefactor; positivity
  have hZ : 0 < Z := pos_normalizer μ r x
  have hZ' : 0 < Z' := pos_normalizer μ (r*s) c
  have hwr : 0 ≤ weight r x u := Real.exp_nonneg _
  have hw1 : 0 ≤ weight 1 0 z := Real.exp_nonneg _
  have hCrel : prefactor E s = prefactor E 1 * C' / C :=
    (eq_div_iff hC.ne').mpr (prefactor_factorization r s hr hs)
  change ENNReal.ofReal (weight r x u / Z) *
      ENNReal.ofReal (prefactor E s * weight s 0 (z-channelMean x r g u)) =
    (ENNReal.ofReal (prefactor E 1 * weight 1 0 z) * ENNReal.ofReal (C'*Z'/(C*Z))) *
      ENNReal.ofReal (weight (r*s) c u / Z')
  rw [← ENNReal.ofReal_mul (div_nonneg hwr hZ.le),
    ← ENNReal.ofReal_mul (mul_nonneg h1.le hw1)]
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h1.le hw1)
    (div_nonneg (mul_nonneg hC'.le hZ'.le) (mul_nonneg hC.le hZ.le)))]
  congr 1
  calc
    _ = (prefactor E s / Z) * (weight r x u * weight s 0 (z-channelMean x r g u)) := by ring
    _ = (prefactor E s / Z) * (weight 1 0 z * weight (r*s) c u) := by
      rw [weight_prod x u z r g s hr hs hvar]
    _ = _ := by
      rw [hCrel]
      field_simp

private theorem shiftedPosteriorKernel_withDensity (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) (r g s : ℝ) :
    shiftedPosteriorKernel μ x r g s = (Kernel.const E μ).withDensity
      (fun z u => posteriorDensity μ (r*s) (shiftedCenter x r g z) u) := by
  have hZ := measurable_normalizer μ (r*s)
  have hK : Measurable (Function.uncurry
      (fun z u => posteriorDensity μ (r*s) (shiftedCenter x r g z) u)) := by
    change Measurable (fun p : E × E =>
      posteriorDensity μ (r*s) (shiftedCenter x r g p.1) p.2)
    unfold posteriorDensity weight shiftedCenter
    fun_prop
  ext z : 1
  rw [shiftedPosteriorKernel_apply, Kernel.withDensity_apply _ hK, Kernel.const_apply]
  rfl

/-- The actual noisy linear observation satisfies Bayes' factorization
with the displayed likelihood ratio and the shifted-center posterior. -/
theorem linearObservationJoint_factorizes (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (g : ℝ) {s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hvar : s^2 + g^2 = 1) :
    linearObservationJoint μ x r g s =
      ((stdGaussian E).withDensity (likelihoodRatio μ x r g s)) ⊗ₘ
        shiftedPosteriorKernel μ x r g s := by
  have hγ : stdGaussian E = (volume : Measure E).withDensity
      (fun z => ENNReal.ofReal (prefactor E 1 * weight 1 0 z)) := by
    have h := map_sqrt_smul_stdGaussian_eq_withDensity (E := E) 1 zero_lt_one
    have he : (fun z : E => (1 : ℝ) • z) = id := by funext z; simp
    rw [Real.sqrt_one, he, Measure.map_id] at h
    simpa only [prefactor, weight, one_pow, mul_one, sub_zero] using h
  have hΓ : Measurable (fun z : E => ENNReal.ofReal (prefactor E 1 * weight 1 0 z)) := by
    unfold weight
    fun_prop
  let f := likelihoodRatio μ x r g s
  have hf : Measurable f := measurable_ratio μ x r g s
  let d := fun z u => posteriorDensity μ (r*s) (shiftedCenter x r g z) u
  have hZ := measurable_normalizer μ (r*s)
  have hd : Measurable (Function.uncurry d) := by
    change Measurable (fun p : E × E => posteriorDensity μ (r*s) (shiftedCenter x r g p.1) p.2)
    unfold posteriorDensity weight shiftedCenter
    fun_prop
  have hK : shiftedPosteriorKernel μ x r g s = (Kernel.const E μ).withDensity d :=
    shiftedPosteriorKernel_withDensity μ x r g s
  have : IsMarkovKernel ((Kernel.const E μ).withDensity d) :=
    hK ▸ shiftedPosteriorKernel_markov μ x g hr hs
  have hobs : (stdGaussian E).withDensity (likelihoodRatio μ x r g s) =
      (volume : Measure E).withDensity
        ((fun z => ENNReal.ofReal (prefactor E 1 * weight 1 0 z)) * f) := by
    rw [MeasureTheory.withDensity_mul _ hΓ hf, hγ]
  rw [linearObservationJoint_density μ x r g hs, hobs, hK,
    Measure.withDensity_compProd_withDensity (κ := Kernel.const E μ) (hΓ.mul hf) hd,
    Measure.compProd_const]
  congr 1
  funext p
  exact density_factorizes μ x p.2 p.1 r g s hr hs hvar

/-- The marginal of the noisy linear observation is precisely the standard
Gaussian weighted by the ratio of the two Gaussian-smoothed prior densities. -/
theorem linearObservation_marginal (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (g : ℝ) {s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hvar : s^2 + g^2 = 1) :
    (linearObservationJoint μ x r g s).fst =
      (stdGaussian E).withDensity (likelihoodRatio μ x r g s) := by
  have : IsMarkovKernel (shiftedPosteriorKernel μ x r g s) :=
    shiftedPosteriorKernel_markov μ x g hr hs
  rw [linearObservationJoint_factorizes μ x g hr hs hvar, Measure.fst_compProd]

/-- Pointwise-in-center disintegration at the gain `g`. The conditional
latent law is `shiftedPosteriorKernel_apply`, at radius `r√(1-g²)`. -/
theorem scalarGain_disintegrates (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} {g : ℝ} (hr : 0 < r) (hg : |g| < 1) :
    let s := Real.sqrt (1-g^2)
    linearObservationJoint μ x r g s =
      (linearObservationJoint μ x r g s).fst ⊗ₘ shiftedPosteriorKernel μ x r g s := by
  intro s
  have hgg := abs_lt.mp hg
  have hσ : 0 < 1-g^2 := by nlinarith [mul_pos (by linarith : 0 < 1-g) (by linarith : 0 < 1+g)]
  have hs : 0 < s := Real.sqrt_pos.mpr hσ
  have hp : s^2 + g^2 = 1 := by
    change (Real.sqrt (1-g^2))^2 + g^2 = 1
    rw [Real.sq_sqrt hσ.le]
    ring
  rw [linearObservation_marginal μ x g hr hs hp]
  exact linearObservationJoint_factorizes μ x g hr hs hp

end ColdStartV13.GaussianObservation
