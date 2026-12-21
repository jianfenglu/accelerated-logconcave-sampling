import ColdStartV13.GaussianObservationTwo
import ColdStartV13.PosteriorMoments
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Moment identities for the genuine gain observation

The identities in v13 Eq. (curvature-mixing) come from the disintegration
in Eq. (obs), not from an assumed conditional expectation or total
covariance equation. Directional statements give the corresponding
operator identities and inequalities by polarization.
-/
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ProbabilityTheory ENNReal NNReal

namespace ColdStartV13.ForceMixing

section KernelMoments

variable {Y A : Type*} [mY : MeasurableSpace Y] [mA : MeasurableSpace A]
variable (ν : Measure Y) [IsProbabilityMeasure ν] (κ : Kernel Y A) [IsMarkovKernel κ]

/-- Conditional integration along the actual posterior kernel. -/
noncomputable def kernelMean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : Kernel Y A) (f : A → V) (y : Y) : V := ∫ a, f a ∂κ y

theorem kernelMean_stronglyMeasurable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : A → V} (hf : StronglyMeasurable f) : StronglyMeasurable (kernelMean κ f) :=
  (hf.comp_measurable measurable_snd).integral_kernel_prod_right' (κ := κ)

theorem integral_kernelMean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : A → V} (hf : Integrable f (ν ⊗ₘ κ).snd) :
    (∫ y, kernelMean κ f y ∂ν) = ∫ a, f a ∂(ν ⊗ₘ κ).snd := by
  unfold kernelMean
  rw [Measure.snd, integral_map measurable_snd.aemeasurable hf.1]
  exact (Measure.integral_compProd (hf.comp_measurable measurable_snd)).symm

theorem kernelMean_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : A → V} (hf : Integrable f (ν ⊗ₘ κ).snd) : Integrable (kernelMean κ f) ν :=
  (hf.comp_measurable measurable_snd).integral_compProd

private theorem ae_fibre_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : A → V} (hf : Integrable f (ν ⊗ₘ κ).snd) :
    ∀ᵐ y ∂ν, Integrable f (κ y) :=
  (Measure.integrable_compProd_iff (hf.comp_measurable measurable_snd).1).1
    (hf.comp_measurable measurable_snd) |>.1

theorem kernelMean_memLp {f : A → ℝ} (hf : StronglyMeasurable f)
    (hf2 : MemLp f 2 (ν ⊗ₘ κ).snd) : MemLp (kernelMean κ f) 2 ν := by
  have hi := (memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2
  have hm := kernelMean_stronglyMeasurable κ hf
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ((kernelMean_integrable ν κ hi).mono' (show AEStronglyMeasurable (fun y => kernelMean κ f y ^ 2) ν from by
      rw [show (fun y => kernelMean κ f y ^ 2) = kernelMean κ f * kernelMean κ f from
        funext fun _ => pow_two _]
      exact (hm.mul hm).aestronglyMeasurable) ?_)
  filter_upwards [ae_fibre_integrable ν κ hi] with y hy
  have hfy := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hy
  have hv : 0 ≤ covariance f f (κ y) := by
    rw [covariance_self hfy.aemeasurable]
    exact variance_nonneg _ _
  rw [covariance_eq_sub hfy hfy] at hv
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two, ← sub_nonneg]
  simpa only [kernelMean, pow_two, Pi.mul_apply] using hv

theorem covariance_kernelMean {f g : A → ℝ} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) (hf2 : MemLp f 2 (ν ⊗ₘ κ).snd)
    (hg2 : MemLp g 2 (ν ⊗ₘ κ).snd) :
    covariance f g (ν ⊗ₘ κ).snd =
      (∫ y, covariance f g (κ y) ∂ν) + covariance (kernelMean κ f) (kernelMean κ g) ν := by
  have hqf := kernelMean_memLp ν κ hf hf2
  have hqg := kernelMean_memLp ν κ hg hg2
  have hfg := hf2.integrable_mul hg2
  have hi := kernelMean_integrable ν κ hfg
  have hq := hqf.integrable_mul hqg
  have h₁ := ae_fibre_integrable ν κ ((memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2)
  have h₂ := ae_fibre_integrable ν κ ((memLp_two_iff_integrable_sq hg2.aestronglyMeasurable).mp hg2)
  have hcov : (fun y => covariance f g (κ y)) =ᵐ[ν]
      (fun y => kernelMean κ (f * g) y - kernelMean κ f y * kernelMean κ g y) := by
    filter_upwards [h₁,h₂] with y hy₁ hy₂
    exact covariance_eq_sub ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hy₁)
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hy₂)
  rw [integral_congr_ae hcov]
  change _ = (∫ y, kernelMean κ (f * g) y - (kernelMean κ f * kernelMean κ g) y ∂ν) + _
  rw [integral_sub hi hq, covariance_eq_sub hf2 hg2, covariance_eq_sub hqf hqg,
    integral_kernelMean ν κ hfg, integral_kernelMean ν κ (hf2.integrable (by norm_num)),
    integral_kernelMean ν κ (hg2.integrable (by norm_num))]
  ring

/-- The explicitly integrated kernel mean is a version of conditioning on the
first coordinate of the actual joint measure. -/
theorem kernelMean_ae_eq_condExp {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : A → V} (hf : StronglyMeasurable f) (hi : Integrable f (ν ⊗ₘ κ).snd) :
    let m := MeasurableSpace.comap (Prod.fst : Y × A → Y) (inferInstance : MeasurableSpace Y)
    (fun p : Y × A => kernelMean κ f p.1) =ᵐ[ν ⊗ₘ κ]
      (ν ⊗ₘ κ)[(fun p : Y × A => f p.2) | m] := by
  dsimp only
  have hm := (@measurable_fst Y A mY mA).comap_le
  have hfst : Measure.map (Prod.fst : Y × A → Y) (ν ⊗ₘ κ) = ν := Measure.fst_compProd ν κ
  have hiQ := kernelMean_integrable ν κ hi
  have hQ : Integrable (fun p : Y × A => kernelMean κ f p.1) (ν ⊗ₘ κ) := by
    have ht : Integrable (kernelMean κ f) (Measure.map Prod.fst (ν ⊗ₘ κ)) := by rwa [hfst]
    exact ht.comp_measurable measurable_fst
  have hA : Integrable (fun p : Y × A => f p.2) (ν ⊗ₘ κ) := hi.comp_measurable measurable_snd
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hA (fun _ _ _ => hQ.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    rw [← setIntegral_map ht (kernelMean_stronglyMeasurable κ hf).aestronglyMeasurable
      measurable_fst.aemeasurable, hfst]
    rw [← integral_indicator ht, ← integral_indicator (measurable_fst ht),
      Measure.integral_compProd (hA.indicator (measurable_fst ht))]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ t
    · rw [Set.indicator_of_mem hy]
      exact integral_congr_ae (Filter.Eventually.of_forall fun a =>
        (Set.indicator_of_mem (show (y,a) ∈ Prod.fst ⁻¹' t from hy)
          (fun p : Y × A => f p.2)).symm)
    · rw [Set.indicator_of_notMem hy]
      symm
      calc
        _ = ∫ _ : A, (0 : V) ∂κ y := integral_congr_ae
          (Filter.Eventually.of_forall fun a =>
            Set.indicator_of_notMem (show (y,a) ∉ Prod.fst ⁻¹' t from hy) _)
        _ = 0 := integral_zero _ _
  · have hpf : Measurable[MeasurableSpace.comap (Prod.fst : Y × A → Y) mY, mY] Prod.fst :=
      measurable_iff_comap_le.mpr le_rfl
    exact ((kernelMean_stronglyMeasurable κ hf).comp_measurable hpf).aestronglyMeasurable

theorem covariance_kernelMean_le {f : A → ℝ} (hf : StronglyMeasurable f)
    (hf2 : MemLp f 2 (ν ⊗ₘ κ).snd) :
    covariance (kernelMean κ f) (kernelMean κ f) ν ≤ covariance f f (ν ⊗ₘ κ).snd := by
  rw [covariance_kernelMean ν κ hf hf hf2 hf2]
  have h : 0 ≤ ∫ y, covariance f f (κ y) ∂ν := by
    apply integral_nonneg
    intro y
    change 0 ≤ covariance f f (κ y)
    rw [covariance_self hf.measurable.aemeasurable]
    exact variance_nonneg _ _
  linarith

/-- Use total covariance and a genuine second-Hessian identity to cancel the
mean posterior Hessian term. The baseline and every conditional law appear
explicitly, so this does not assume the manuscript's mixing identity. -/
theorem hessian_kernelMean {f g D : A → ℝ} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) (hf2 : MemLp f 2 (ν ⊗ₘ κ).snd)
    (hg2 : MemLp g 2 (ν ⊗ₘ κ).snd) (hD : Integrable D (ν ⊗ₘ κ).snd)
    {H : Y → ℝ} {H₀ : ℝ}
    (hH : ∀ y, H y = kernelMean κ D y - covariance f g (κ y))
    (hH₀ : H₀ = (∫ a, D a ∂(ν ⊗ₘ κ).snd) - covariance f g (ν ⊗ₘ κ).snd) :
    (∫ y, H y ∂ν) - H₀ = covariance (kernelMean κ f) (kernelMean κ g) ν := by
  have hq := (kernelMean_memLp ν κ hf hf2).integrable_mul (kernelMean_memLp ν κ hg hg2)
  have hfg := kernelMean_integrable ν κ (hf2.integrable_mul hg2)
  have hc : Integrable (fun y => covariance f g (κ y)) ν := by
    apply Integrable.congr (hfg.sub hq)
    filter_upwards
      [ae_fibre_integrable ν κ ((memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2),
       ae_fibre_integrable ν κ ((memLp_two_iff_integrable_sq hg2.aestronglyMeasurable).mp hg2)] with y hy hz
    exact (covariance_eq_sub ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hy)
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hz)).symm
  rw [integral_congr_ae (Filter.Eventually.of_forall hH),
    integral_sub (kernelMean_integrable ν κ hD) hc, integral_kernelMean ν κ hD, hH₀,
    covariance_kernelMean ν κ hf hg hf2 hg2]
  ring

end KernelMoments

section GaussianForces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open GaussianConvolution GibbsCurvature GaussianObservation GaussianObservationTwo

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Manuscript §1's vector-valued mean force. -/
noncomputable def meanForce (μ : Measure E) (F : E → ℝ) (r : ℝ) (x : E) : E :=
  ∫ a, gradient F a ∂posterior μ r x

/-- The canonical smoothed Hessian in two specified directions. -/
noncomputable def smoothHessian (μ : Measure E) (r : ℝ) (x v w : E) : ℝ :=
  fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) x v w

private theorem gradient_lipschitz_memLp (μ : Measure E) [IsProbabilityMeasure μ]
    {F : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    {r : ℝ} (hr : 0 < r) (x : E) : MemLp (gradient F) 2 (posterior μ r x) := by
  let p := posterior μ r x
  have : IsProbabilityMeasure p := (PosteriorMoments.position_memLp μ hr x).1
  have hpos := (PosteriorMoments.position_memLp μ hr x).2
  let g := fun a => gradient F a - gradient F 0
  have hg : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun a b => by
    simpa only [g, dist_eq_norm, sub_sub_sub_cancel_right] using hL.dist_le_mul a b
  have h := hg.comp_memLp (by simp [g]) hpos
  have hc : MemLp (fun _ : E => gradient F 0) 2 p := memLp_const _
  exact (memLp_congr_ae (Filter.Eventually.of_forall
    (fun a => by simp [g, Pi.add_apply]))).mp (h.add hc)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_as_gradient (F : E → ℝ) (a v : E) :
    fderiv ℝ F a v = inner ℝ v (gradient F a) := by
  have h := congrFun (@toDual_comp_gradient ℝ E _ _ _ _ F) a
  change toDual ℝ E (gradient F a) = _ at h
  rw [← h, toDual_apply_apply, real_inner_comm]

omit [BorelSpace E] in
private theorem project_gradient_mean {p : Measure E} {F : E → ℝ}
    (h : Integrable (gradient F) p) (v : E) :
    (∫ a, fderiv ℝ F a v ∂p) = inner ℝ v (∫ a, gradient F a ∂p) := by
  simp only [fderiv_as_gradient]
  exact (innerSL ℝ v).integral_comp_comm h

theorem scalarObservation_snd (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) (r g s : ℝ) :
    (linearObservationJoint μ x r g s).snd = posterior μ r x := by
  unfold linearObservationJoint Measure.snd
  rw [Measure.map_map measurable_snd (by unfold channelMean; fun_prop)]
  change Measure.map Prod.fst ((posterior μ r x).prod (stdGaussian E)) = _
  simp

theorem pairObservation_snd (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) (r g₁ g₂ : ℝ) :
    (pairObservationJoint μ x r g₁ g₂).snd = posterior μ r x := by
  unfold pairObservationJoint Measure.snd
  rw [Measure.map_map measurable_snd (by unfold channelNoise; fun_prop)]
  change Measure.map Prod.fst ((posterior μ r x).prod ((stdGaussian E).prod (stdGaussian E))) = _
  simp

variable {Y : Type*} [MeasurableSpace Y]

/-- Any genuine posterior disintegration gives the vector tower without C².
Only the existing Gaussian posterior position moment and Lipschitz force are
needed, so arbitrary probability priors are allowed (including the Gibbs law). -/
theorem revealedForce_tower (μ : Measure E) [IsProbabilityMeasure μ]
    (F : E → ℝ) {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (ν : Measure Y) [IsProbabilityMeasure ν] (κ : Kernel Y E) [IsMarkovKernel κ]
    {r t : ℝ} (hr : 0 < r) (x : E) (y : Y → E)
    (hbase : (ν ⊗ₘ κ).snd = posterior μ r x)
    (hpost : ∀ z, κ z = posterior μ t (y z)) :
    (∫ z, meanForce μ F t (y z) ∂ν) = meanForce μ F r x := by
  have h : Integrable (gradient F) (ν ⊗ₘ κ).snd := by
    rw [hbase]
    have := (PosteriorMoments.position_memLp μ hr x).1
    exact (gradient_lipschitz_memLp μ hL hr x).integrable (by norm_num)
  have ht := integral_kernelMean ν κ h
  rw [hbase] at ht
  simpa only [kernelMean, hpost, meanForce] using ht

/-- Smooth Gibbs version of the exact equality and first comparison in
Eq. (curvature-mixing), with no supplied moment or covariance hypothesis.
The quantitative Brascamp--Lieb comparison is separate from this identity. -/
theorem revealedForce_Gibbs_mixing {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (ν : Measure Y) [IsProbabilityMeasure ν] (κ : Kernel Y E) [IsMarkovKernel κ]
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : E) (y : Y → E)
    (hbase : (ν ⊗ₘ κ).snd = posterior (gibbs F) r x)
    (hpost : ∀ z, κ z = posterior (gibbs F) t (y z)) (v w : E) :
    let μ := gibbs F
    let Q := fun z => meanForce μ F t (y z)
    ((∫ z, Q z ∂ν) = meanForce μ F r x) ∧
    ((∫ z, smoothHessian μ t (y z) v w ∂ν) - smoothHessian μ r x v w =
      covariance (fun z => inner ℝ v (Q z)) (fun z => inner ℝ w (Q z)) ν) ∧
    covariance (fun z => inner ℝ v (Q z)) (fun z => inner ℝ v (Q z)) ν ≤
      covariance (fun a => inner ℝ v (gradient F a)) (fun a => inner ℝ v (gradient F a))
        (posterior μ r x) := by
  intro μ Q
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  have hLf := PosteriorMoments.lipschitz_fderiv_of_gradient hL
  let f := fun a : E => fderiv ℝ F a v
  let g := fun a : E => fderiv ℝ F a w
  let D := fun a : E => fderiv ℝ (fderiv ℝ F) a v w
  have hf : StronglyMeasurable f := by
    simp only [f, fderiv_as_gradient]
    exact (continuous_const.inner hL.continuous).stronglyMeasurable
  have hg : StronglyMeasurable g := by
    simp only [g, fderiv_as_gradient]
    exact (continuous_const.inner hL.continuous).stronglyMeasurable
  have hm := PosteriorMoments.posterior_moments μ hF hLf hr x
  have hf2 : MemLp f 2 (ν ⊗ₘ κ).snd := by rw [hbase]; exact hm.score_coordinate v
  have hg2 : MemLp g 2 (ν ⊗ₘ κ).snd := by rw [hbase]; exact hm.score_coordinate w
  have hD : Integrable D (ν ⊗ₘ κ).snd := by rw [hbase]; exact hm.hessian_coordinate v w
  have hpoint (u : E) (z : Y) :
      kernelMean κ (fun a => fderiv ℝ F a u) z = inner ℝ u (Q z) := by
    unfold kernelMean
    rw [hpost]
    have := (PosteriorMoments.position_memLp μ ht (y z)).1
    exact project_gradient_mean ((gradient_lipschitz_memLp μ hL ht (y z)).integrable (by norm_num)) u
  have hv' : kernelMean κ f = fun z => inner ℝ v (Q z) := funext (hpoint v)
  have hw' : kernelMean κ g = fun z => inner ℝ w (Q z) := funext (hpoint w)
  refine ⟨revealedForce_tower μ F hL ν κ hr x y hbase hpost, ?_, ?_⟩
  · rw [← hv', ← hw']
    refine hessian_kernelMean ν κ hf hg hf2 hg2 hD ?_ ?_
    · intro z
      unfold kernelMean
      rw [hpost]
      exact PosteriorMoments.gibbs_hessian_eq_of_integrable hF hLf hZ ht (y z) v w
    · rw [hbase]
      exact PosteriorMoments.gibbs_hessian_eq_of_integrable hF hLf hZ hr x v w
  · have hi := covariance_kernelMean_le ν κ hf hf2
    rw [hv', hbase] at hi
    simpa only [f, fderiv_as_gradient] using hi

theorem scalarObservation_probability (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (hr : 0 < r) (g s : ℝ) :
    IsProbabilityMeasure (linearObservationJoint μ x r g s) := by
  have := (PosteriorMoments.position_memLp μ hr x).1
  unfold linearObservationJoint
  apply (Measure.isProbabilityMeasure_map_iff ?_).2 inferInstance
  unfold channelMean
  fun_prop

theorem pairObservation_probability (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (hr : 0 < r) (g₁ g₂ : ℝ) :
    IsProbabilityMeasure (pairObservationJoint μ x r g₁ g₂) := by
  have := (PosteriorMoments.position_memLp μ hr x).1
  unfold pairObservationJoint
  apply (Measure.isProbabilityMeasure_map_iff ?_).2 inferInstance
  unfold channelNoise
  fun_prop

/-- For a genuine Gaussian observation joint law, its explicit posterior
mean force is the conditional expectation along the observed coordinate. -/
theorem revealedForce_ae_eq_condExp (μ : Measure E) [IsProbabilityMeasure μ]
    (F : E → ℝ) {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (J : Measure (Y × E)) [IsProbabilityMeasure J]
    (κ : Kernel Y E) [IsMarkovKernel κ]
    {r t : ℝ} (hr : 0 < r) (x : E) (y : Y → E)
    (hjoint : J = J.fst ⊗ₘ κ) (hbase : J.snd = posterior μ r x)
    (hpost : ∀ z, κ z = posterior μ t (y z)) :
    let m := MeasurableSpace.comap (Prod.fst : Y × E → Y) (inferInstance : MeasurableSpace Y)
    (fun p : Y × E => meanForce μ F t (y p.1)) =ᵐ[J]
      J[(fun p : Y × E => gradient F p.2) | m] := by
  have h : Integrable (gradient F) (J.fst ⊗ₘ κ).snd := by
    rw [← hjoint, hbase]
    have := (PosteriorMoments.position_memLp μ hr x).1
    exact (gradient_lipschitz_memLp μ hL hr x).integrable (by norm_num)
  have he := kernelMean_ae_eq_condExp J.fst κ hL.continuous.stronglyMeasurable h
  rw [← hjoint] at he
  simpa only [kernelMean, hpost, meanForce] using he

/-- The exact §3 tower and covariance identities for the raw signed one-row
generator (including zero gain), not for a hypothesized output law. -/
theorem scalar_gain_Gibbs_mixing {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r s g : ℝ} (hr : 0 < r) (hs : 0 < s) (hvar : s^2+g^2=1) (v w : E) :
    let μ := gibbs F
    let ν := (linearObservationJoint μ x r g s).fst
    let y := shiftedCenter x r g
    let Q := fun z => meanForce μ F (r*s) (y z)
    ((∫ z, Q z ∂ν) = meanForce μ F r x) ∧
    ((∫ z, smoothHessian μ (r*s) (y z) v w ∂ν) - smoothHessian μ r x v w =
      covariance (fun z => inner ℝ v (Q z)) (fun z => inner ℝ w (Q z)) ν) ∧
    covariance (fun z => inner ℝ v (Q z)) (fun z => inner ℝ v (Q z)) ν ≤
      covariance (fun a => inner ℝ v (gradient F a)) (fun a => inner ℝ v (gradient F a))
        (posterior μ r x) := by
  intro μ ν y Q
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  have : IsProbabilityMeasure (linearObservationJoint μ x r g s) :=
    scalarObservation_probability μ x hr g s
  let κ := shiftedPosteriorKernel μ x r g s
  have : IsMarkovKernel κ := shiftedPosteriorKernel_markov μ x g hr hs
  have hbase : (ν ⊗ₘ κ).snd = posterior μ r x := by
    have hJ : linearObservationJoint μ x r g s = ν ⊗ₘ κ := by
      change _ = (linearObservationJoint μ x r g s).fst ⊗ₘ _
      rw [linearObservation_marginal μ x g hr hs hvar]
      exact linearObservationJoint_factorizes μ x g hr hs hvar
    rw [← hJ]
    exact scalarObservation_snd μ x r g s
  exact revealedForce_Gibbs_mixing hF hL hZ ν κ hr (mul_pos hr hs) x y hbase
    (shiftedPosteriorKernel_apply μ x r g s) v w

/-- The exact §3 tower and covariance identities for the raw two-row
generator (including zero gain), with the manuscript's reduced radius
and linear backprojection. -/
theorem pair_gain_Gibbs_mixing {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r g₁ g₂ : ℝ} (hr : 0 < r) (hg : g₁^2+g₂^2 < 1) (v w : E) :
    let μ := gibbs F
    let ν := (pairObservationJoint μ x r g₁ g₂).fst
    let y := fun z : E × E => x + r • (g₁ • z.1 + g₂ • z.2)
    let Q := fun z => meanForce μ F (r*noiseScale g₁ g₂) (y z)
    ((∫ z, Q z ∂ν) = meanForce μ F r x) ∧
    ((∫ z, smoothHessian μ (r*noiseScale g₁ g₂) (y z) v w ∂ν) - smoothHessian μ r x v w =
      covariance (fun z => inner ℝ v (Q z)) (fun z => inner ℝ w (Q z)) ν) ∧
    covariance (fun z => inner ℝ v (Q z)) (fun z => inner ℝ v (Q z)) ν ≤
      covariance (fun a => inner ℝ v (gradient F a)) (fun a => inner ℝ v (gradient F a))
        (posterior μ r x) := by
  intro μ ν y Q
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  have : IsProbabilityMeasure (pairObservationJoint μ x r g₁ g₂) :=
    pairObservation_probability μ x hr g₁ g₂
  let κ := pairPosteriorKernel μ x r g₁ g₂
  have : IsMarkovKernel κ := pairPosteriorKernel_markov μ x hr hg
  have hbase : (ν ⊗ₘ κ).snd = posterior μ r x := by
    rw [← pairObservationJoint_disintegrates μ x hr hg]
    exact pairObservation_snd μ x r g₁ g₂
  have hs : 0 < noiseScale g₁ g₂ := Real.sqrt_pos.mpr (by
    unfold gainNorm
    rw [Real.sq_sqrt (by positivity)]
    linarith)
  exact revealedForce_Gibbs_mixing hF hL hZ ν κ hr (mul_pos hr hs) x y hbase
    (pairPosteriorKernel_apply μ x r g₁ g₂) v w


/-- The posterior mean force really is the gradient of the negative log
of the smoothed Gibbs density, also for C¹ potentials with Lipschitz gradient.
No Hessian of the original potential and no score-flow identity is assumed. -/
theorem meanForce_eq_gradient_smoothed {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (x : E) :
    meanForce (gibbs F) F r x = gradient (smoothedPotential (gibbs F) r) x := by
  open ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity in
  let μ := gibbs F
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  let q := posterior μ r x
  have hqpos := PosteriorMoments.position_memLp μ hr x
  have : IsProbabilityMeasure q := hqpos.1
  have hA : MemLp (id : E → E) 2 q := hqpos.2
  have hB : MemLp (gradient F) 2 q := gradient_lipschitz_memLp μ hL hr x
  let k : ℝ := (r^2)⁻¹
  let W : E → ℝ := fun a => F a + (k/2)*‖a-x‖^2
  have hq : q = GaussianGibbsIBP.gibbs W := GaussianGibbsIBP.posterior_eq_gibbs_precision F hZ r x
  have hWc : Continuous W := hF.continuous.add
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hWZ : Integrable (fun a => Real.exp (-W a)) (volume : Measure E) := by
    apply hZ.mono' (Real.continuous_exp.comp hWc.neg).stronglyMeasurable.aestronglyMeasurable
    filter_upwards with a
    change ‖Real.exp (-W a)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hnonneg : 0 ≤ (k/2) * ‖a-x‖^2 := by unfold k; positivity
    change -(F a + (k/2)*‖a-x‖^2) ≤ -F a
    linarith
  have hFd := hF.differentiable (by norm_num)
  have hW (a : E) : HasFDerivAt W (fderiv ℝ F a + k • innerSL ℝ (a-x)) a := by
    convert (hFd a).hasFDerivAt.add (((hasFDerivAt_id a).sub_const x).norm_sq.const_mul (k/2))
      using 1
    · rfl
    · ext
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq]
      ring
  apply (toDual ℝ E).injective
  ext v
  have hc : ∀ a, fderiv ℝ W a v = fderiv ℝ F a v + k*inner ℝ v (a-x) := by
    intro a
    rw [(hW a).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm (a-x) v]
  have hA' : MemLp (fun a => inner ℝ v (a-x)) 2 q :=
    (hA.sub (memLp_const x)).const_inner v
  have hB' : MemLp (fun a => fderiv ℝ F a v) 2 q := by
    simp only [fderiv_as_gradient]
    exact hB.const_inner v
  have hsum : MemLp (fun a => fderiv ℝ W a v) 2 (GaussianGibbsIBP.gibbs W) := by
    rw [← hq]
    simp only [hc]
    exact hB'.add (hA'.const_mul k)
  have : IsProbabilityMeasure (GaussianGibbsIBP.gibbs W) := by rw [← hq]; infer_instance
  have hWm := GaussianGibbsIBP.integral_fderiv_eq_integral_score_mul W (fun _ => 1) v
    (fun a => (hW a).differentiableAt) (differentiable_const 1) hWZ
    hsum (memLp_const 1) (by simp)
  have hz : (∫ a, fderiv ℝ W a v ∂q) = 0 := by
    rw [hq]
    simpa using hWm.symm
  simp only [hc] at hz
  rw [integral_add (hB'.integrable (by norm_num)) ((hA'.const_mul k).integrable (by norm_num)),
    integral_const_mul] at hz
  have hAint : Integrable (id : E → E) q := hA.integrable (by norm_num)
  have hAx : Integrable (fun a => a-x) q := hAint.sub (integrable_const x)
  change (∫ a, fderiv ℝ F a v ∂q) + k*(∫ a, inner ℝ v (a-x) ∂q) = 0 at hz
  rw [show (∫ a, inner ℝ v (a-x) ∂q) = inner ℝ v ((∫ a, a ∂q)-x) from by
    change (∫ a, innerSL ℝ v (a-x) ∂q) = _
    have hsub := integral_sub hAint (integrable_const x : Integrable (fun _ : E => x) q)
    change (∫ a, a-x ∂q) = (∫ a, a ∂q) - ∫ _ : E, x ∂q at hsub
    rw [(innerSL ℝ v).integral_comp_comm hAx, hsub]
    simp] at hz
  have hC : 0 < ((Real.sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ E := by positivity
  have hT := (gaussian_convolution_derivatives μ (sq_pos_of_pos hr) hC).2.1 x v
  change fderiv ℝ (smoothedPotential μ r) x v = inner ℝ (x - ∫ a, a ∂q) v / r^2 at hT
  rw [toDual_apply_apply]
  have hd := congrFun (@toDual_comp_gradient ℝ E _ _ _ _ (smoothedPotential μ r)) x
  change toDual ℝ E (gradient (smoothedPotential μ r) x) = _ at hd
  rw [hd, hT]
  have hproj := project_gradient_mean (hB.integrable (by norm_num)) v
  change (∫ a, fderiv ℝ F a v ∂q) = inner ℝ v (meanForce μ F r x) at hproj
  rw [real_inner_comm, ← hproj]
  rw [real_inner_comm, inner_sub_right, ← neg_sub, ← inner_sub_right, div_eq_mul_inv]
  change (∫ a, fderiv ℝ F a v ∂q) = -inner ℝ v ((∫ a, a ∂q)-x) * k
  linarith

end GaussianForces

end ColdStartV13.ForceMixing
