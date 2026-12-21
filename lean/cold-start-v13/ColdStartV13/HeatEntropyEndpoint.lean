import ColdStartV13.HeatTail
import ColdStartV13.HeatEntropyDrop
import ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
import ColdStartV13.Reuse.TauCeti.ConditionalKL

/-!
# The large-variance endpoint of relative entropy under Gaussian smoothing

The actual noisy marginals are compared by data processing from a joint law
with a retained coupling of the two centers. The conditional Gaussian KL
is exactly squared center distance divided by twice the variance. No
log-Sobolev, Talagrand or Fisher bound is used.

The translated Gaussian likelihood calculation adapts Samplinglib's
`GaussianLikelihood`, revision 9af99ffa3ff281d016cd5ecac34ba4512ec144dd,
Apache-2.0; see `vendor/samplinglib-gibbs/LICENSE` and attribution notices.
-/
namespace ColdStartV13.HeatEntropyEndpoint

open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Filter
open ColdStartV13.HeatTail
open ColdStartV13.TauCetiPort
open ColdStartV13.Reuse.Samplinglib
open scoped Topology ENNReal ProbabilityTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def noisyCenter (t : ℝ) (x : E) : Measure E :=
  (stdGaussian E).map (fun z => x + Real.sqrt t • z)

private theorem noisyCenter_probability (t : ℝ) (x : E) :
    IsProbabilityMeasure (noisyCenter t x) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable
    (fun z : E => x+Real.sqrt t • z) (stdGaussian E))).2 inferInstance

private theorem noisyCenter_density {t : ℝ} (ht : 0 < t) (x : E) :
    noisyCenter t x = (volume : Measure E).withDensity (fun z =>
      ENNReal.ofReal (((Real.sqrt (2*Real.pi*t))⁻¹)^Module.finrank ℝ E *
        Real.exp (-‖z-x‖^2/(2*t)))) := by
  have hmap : noisyCenter t x =
      ((stdGaussian E).map (fun z : E => Real.sqrt t • z)).map (MeasurableEquiv.addLeft x) := by
    unfold noisyCenter
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hv : (volume : Measure E).map (MeasurableEquiv.addLeft x) = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self x
  rw [hmap, IsotropicGaussianDensity.map_sqrt_smul_stdGaussian_eq_withDensity t ht,
    RadonNikodym.measurableEquiv_map_withDensity (MeasurableEquiv.addLeft x) _ (by fun_prop), hv]
  congr 1
  funext z
  simp [MeasurableEquiv.addLeft, sub_eq_add_neg, add_comm]

/-- The exact conditional cost, in extended KL, for two actual shifted
isotropic Gaussians of equal positive variance. -/
theorem noisyCenter_kl {t : ℝ} (ht : 0 < t) (x y : E) :
    klDiv (noisyCenter t x) (noisyCenter t y) = ENNReal.ofReal (‖x-y‖^2/(2*t)) := by
  let A := noisyCenter t x
  let B := noisyCenter t y
  let : IsProbabilityMeasure A := noisyCenter_probability t x
  let : IsProbabilityMeasure B := noisyCenter_probability t y
  let L := fun z : E => inner ℝ (x-y) (z-y)/t - ‖x-y‖^2/(2*t)
  let D := fun z : E => ENNReal.ofReal (Real.exp (L z))
  have hL : Measurable L := by dsimp only [L]; fun_prop
  have hD : Measurable D := by dsimp only [D]; fun_prop
  have hab : A = B.withDensity D := by
    rw [show A = noisyCenter t x from rfl, show B = noisyCenter t y from rfl,
      noisyCenter_density ht x, noisyCenter_density ht y, ← withDensity_mul _ (by fun_prop) hD]
    congr 1
    funext z
    change ENNReal.ofReal (_ * Real.exp _) = ENNReal.ofReal (_ * Real.exp _) * ENNReal.ofReal (Real.exp (L z))
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [mul_assoc, ← Real.exp_add]
    congr 2
    have hnorm : ‖z-x‖^2 = ‖z-y‖^2 - 2*inner ℝ (x-y) (z-y)+‖x-y‖^2 := by
      rw [show z-x = (z-y)-(x-y) by abel, norm_sub_sq_real, real_inner_comm]
    rw [hnorm]
    dsimp only [L]
    field_simp
    ring
  have hac : A ≪ B := by rw [hab]; exact withDensity_absolutelyContinuous _ _
  have hrn : A.rnDeriv B =ᵐ[B] D := by rw [hab]; exact Measure.rnDeriv_withDensity _ hD
  have hllr : llr A B =ᵐ[A] L := by
    filter_upwards [hac.ae_eq hrn] with z hz
    simp only [llr, hz, D, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hpull (z : E) : L (x+Real.sqrt t • z) =
      ‖x-y‖^2/(2*t)+ inner ℝ (x-y) z/Real.sqrt t := by
    dsimp only [L]
    rw [show x+Real.sqrt t • z-y = (x-y)+Real.sqrt t • z by abel,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [show t = (Real.sqrt t)^2 from (Real.sq_sqrt ht.le).symm,
      Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
    ring
  have hz : Integrable (id : E → E) (stdGaussian E) := IsGaussian.integrable_id
  have hlZ : Integrable (fun z : E => inner ℝ (x-y) z) (stdGaussian E) :=
    (innerSL ℝ (x-y)).integrable_comp hz
  have hI : Integrable L A := by
    apply (integrable_map_measure hL.aestronglyMeasurable
      (by fun_prop : AEMeasurable (fun z : E => x+Real.sqrt t • z) (stdGaussian E))).2
    simp_rw [Function.comp_def, hpull]
    exact (integrable_const _).add (hlZ.div_const _)
  have hm : ∫ z, inner ℝ (x-y) z ∂(stdGaussian E) = 0 := by
    change (∫ z : E, (innerSL ℝ (x-y)) (id z) ∂(stdGaussian E)) = 0
    rw [(innerSL ℝ (x-y)).integral_comp_comm hz]
    simp [integral_id_stdGaussian]
  have he : ∫ z, L z ∂A = ‖x-y‖^2/(2*t) := by
    rw [show A = (stdGaussian E).map (fun z => x+Real.sqrt t • z) from rfl,
      integral_map (by fun_prop) hL.aestronglyMeasurable]
    simp_rw [hpull]
    rw [integral_add (integrable_const _) (hlZ.div_const _), integral_div, integral_div, hm]
    simp
  change klDiv A B = _
  rw [klDiv_of_ac_of_integrable hac (hI.congr hllr.symm), integral_congr_ae hllr, he]
  simp

/-- Common Gaussian noise can be attached after any joint law of centers.
This comparison holds for the same measurable kernel, not just a pointwise
Gaussian approximation. -/
def noisyCenterKernel (t : ℝ) : Kernel E E :=
  ((Kernel.deterministic (id : E → E) measurable_id) ×ₖ Kernel.const E (stdGaussian E)).map
    (fun z : E × E => z.1 + Real.sqrt t • z.2)

instance (t : ℝ) : IsMarkovKernel (noisyCenterKernel (E := E) t) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

private theorem noisyCenterKernel_apply (t : ℝ) (x : E) :
    noisyCenterKernel t x = noisyCenter t x := by
  unfold noisyCenterKernel noisyCenter
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem heatLaw_eq_noisyCenter (p : Measure E) [IsProbabilityMeasure p] (t : ℝ) :
    heatLaw p t = noisyCenterKernel t ∘ₘ p := by
  apply Measure.ext_of_lintegral
  intro f hf
  unfold heatLaw
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop),
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  apply lintegral_congr
  intro x
  rw [noisyCenterKernel_apply, noisyCenter, lintegral_map hf (by fun_prop)]

/-- Gaussian smoothing turns the squared displacement of *any* coupling
into an upper bound on the KL of the smoothed marginals. -/
theorem heatLaw_klDiv_le_coupling (γ : Measure (E × E)) [IsProbabilityMeasure γ]
    {t : ℝ} (ht : 0 < t) :
    klDiv (heatLaw γ.fst t) (heatLaw γ.snd t) ≤
      ∫⁻ xy, ENNReal.ofReal (‖xy.1-xy.2‖^2/(2*t)) ∂γ := by
  let K : Kernel (E × E) E := (noisyCenterKernel t).comap Prod.fst measurable_fst
  let J : Kernel (E × E) E := (noisyCenterKernel t).comap Prod.snd measurable_snd
  have heK : K ∘ₘ γ = heatLaw γ.fst t := by
    rw [heatLaw_eq_noisyCenter, Measure.fst, ← Measure.deterministic_comp_eq_map measurable_fst,
      Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]
  have heJ : J ∘ₘ γ = heatLaw γ.snd t := by
    rw [heatLaw_eq_noisyCenter, Measure.snd, ← Measure.deterministic_comp_eq_map measurable_snd,
      Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]
  have h := klDiv_map_le (γ ⊗ₘ K) (γ ⊗ₘ J) measurable_snd
  change klDiv (γ ⊗ₘ K).snd (γ ⊗ₘ J).snd ≤ _ at h
  rw [Measure.snd_compProd, Measure.snd_compProd, heK, heJ, klDiv_compProd_right] at h
  convert h using 1
  apply lintegral_congr
  intro z
  simpa only [K, J, Kernel.comap_apply, noisyCenterKernel_apply] using (noisyCenter_kl ht z.1 z.2).symm

/-- The relative KL of two Gaussian-smoothed priors with finite quadratic
coupling cost tends to zero at infinite variance. No Fisher input is used. -/
theorem tendsto_heatLaw_klDiv_atTop_of_coupling (γ : Measure (E × E))
    [IsProbabilityMeasure γ] (hγ : Integrable (fun z => ‖z.1-z.2‖^2) γ) :
    Tendsto (fun t => klDiv (heatLaw γ.fst t) (heatLaw γ.snd t)) atTop (𝓝 0) := by
  let C := ∫ z, ‖z.1-z.2‖^2 ∂γ
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (C/(2*t))) atTop (𝓝 0) := by
    have he (t : ℝ) : C/(2*t) = (C/2)/t := by rw [← div_div]
    simpa only [he, Function.comp_def, id_eq, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        ((tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_div_atTop (C/2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine (heatLaw_klDiv_le_coupling γ ht).trans_eq ?_
  have hi : Integrable (fun z : E × E => ‖z.1-z.2‖^2/(2*t)) γ := hγ.div_const _
  have hn : ∀ᵐ z : E × E ∂γ, 0 ≤ ‖z.1-z.2‖^2/(2*t) :=
    Eventually.of_forall fun _ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_div]

/-- The actual high-noise endpoint for all priors with finite second moments.
The independent coupling has finite quadratic displacement. -/
theorem tendsto_heatLaw_klDiv_atTop (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : MemLp (fun x : E => x) 2 p)
    (hq : MemLp (fun x : E => x) 2 q) :
    Tendsto (fun t => klDiv (heatLaw p t) (heatLaw q t)) atTop (𝓝 0) := by
  have hm : MemLp (fun z : E × E => z.1-z.2) 2 (p.prod q) := (hp.comp_fst q).sub (hq.comp_snd p)
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  simpa only [Measure.fst_prod, Measure.snd_prod] using tendsto_heatLaw_klDiv_atTop_of_coupling (p.prod q) hi

end
end ColdStartV13.HeatEntropyEndpoint
