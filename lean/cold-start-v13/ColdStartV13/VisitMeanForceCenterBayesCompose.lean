import ColdStartV13.VisitMeanForceZeroGainBayes
import ColdStartV13.HeatPosteriorJointMoments

namespace ColdStartV13.VisitMeanForceCenterBayesCompose
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.BoundedBackwardHeat ColdStartV13.HeatEndpoint
open ColdStartV13.HeatPosteriorJointMoments ColdStartV13.VisitMeanForceZeroGainBayes
open scoped ENNReal ProbabilityTheory
open private normalizer_pos prefactor_pos weight_le_one from ColdStartV13.HeatEquation
open private posterior_density from ColdStartV13.VisitMeanForceZeroGainBayes
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The posterior's literal normalized backward weight, first averaged
over one independent heat increment. The same normalization gives
the posterior's exact sum of variances. -/
theorem averaged_weight (ρ : Measure E) [IsProbabilityMeasure ρ] (x a : E) {t v : ℝ}
    (ht : 0<t) (hv : 0<v) :
    (∫⁻ z,ENNReal.ofReal (weight v x (a+Real.sqrt t • z)/normalizer (heatLaw ρ t) v x)
      ∂(stdGaussian E))=
       ENNReal.ofReal (weight (t+v) x a/normalizer ρ (t+v) x) := by
  let p := heatLaw ρ t
  let : IsProbabilityMeasure p := isProbabilityMeasure_heatLaw ρ t
  let Z := normalizer p v x
  let U := normalizer ρ (t+v) x
  let F := fun z : E=>a+Real.sqrt t • z
  have hpref : 0<prefactor E v := prefactor_pos hv
  have hZ : 0<Z := normalizer_pos p hv x
  have hU : 0<U := normalizer_pos ρ (add_pos ht hv) x
  have hF : Measurable F := by unfold F; fun_prop
  have hw : Measurable (weight v x) := by unfold weight; fun_prop
  have hwp (u : E) : 0≤weight v x u := by unfold weight; positivity
  have hI : Integrable (fun z=>weight v x (F z)/Z) (stdGaussian E) := by
    refine Integrable.of_bound ((hw.comp hF).div_const _).aestronglyMeasurable Z⁻¹ (ae_of_all _ (fun z=>?_))
    rw [Real.norm_of_nonneg (div_nonneg (hwp (F z)) hZ.le)]
    simpa only [one_div] using div_le_div_of_nonneg_right (weight_le_one hv x (F z)) hZ.le
  have hφ : heatLaw (Measure.dirac a) t=(stdGaussian E).map F := by
    unfold heatLaw
    rw [Measure.dirac_prod,Measure.map_map (by fun_prop) measurable_prodMk_left]
    rfl
  have hO : (∫ z,weight v x (F z) ∂stdGaussian E)=normalizer (heatLaw (Measure.dirac a) t) v x := by
    unfold normalizer
    rw [hφ,integral_map hF.aemeasurable hw.aestronglyMeasurable]
  have ha : prefactor E v*normalizer (heatLaw (Measure.dirac a) t) v x =
      prefactor E (t+v)*weight (t+v) x a := by
    have h := congrFun (heat_density_add (Measure.dirac a) ht hv) x
    change prefactor E v*normalizer (heatLaw (Measure.dirac a) t) v x=
      density (Measure.dirac a) (t+v) x at h
    rwa [density_dirac_heat] at h
  have hρ : prefactor E v*Z=prefactor E (t+v)*U :=
    congrFun (heat_density_add ρ ht hv) x
  change (∫⁻ z,ENNReal.ofReal (weight v x (F z)/Z) ∂stdGaussian E)=_
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun z=>div_nonneg (hwp (F z)) hZ.le)),
    integral_div,hO]
  congr 1
  apply (div_eq_div_iff hZ.ne' hU.ne').mpr
  apply mul_left_cancel₀ hpref.ne'
  calc
    _ = (prefactor E v*normalizer (heatLaw (Measure.dirac a) t) v x)*U := by ring
    _ = (prefactor E (t+v)*weight (t+v) x a)*U := by rw [ha]
    _ = weight (t+v) x a*(prefactor E (t+v)*U) := by ring
    _ = weight (t+v) x a*(prefactor E v*Z) := by rw [hρ]
    _ = _ := by ring

/-- Stronger exact heat posterior tower: the one-edge posterior kernel
composed with the actual second heat posterior is the posterior at
the sum of the two original variances. This recovers the exact leaf
center marginal, not merely a posterior-mix-back statistical test. -/
theorem posterior_comp_heat (ρ : Measure E) [IsProbabilityMeasure ρ] (x : E) {t v : ℝ}
    (ht : 0<t) (hv : 0<v) :
    ColdStartV13.GaussianPosterior.posteriorKernel ρ (Real.sqrt t) ∘ₘ
        posterior (heatLaw ρ t) v x =
      posterior ρ (t+v) x := by
  let P := heatLaw ρ t
  let D := fun y=>ENNReal.ofReal (weight v x y/normalizer P v x)
  let U := fun a=>ENNReal.ofReal (weight (t+v) x a/normalizer ρ (t+v) x)
  let κ := ColdStartV13.GaussianPosterior.posteriorKernel ρ (Real.sqrt t)
  let : IsMarkovKernel κ := ColdStartV13.GaussianPosterior.posteriorKernel_markov ρ (Real.sqrt_pos.mpr ht)
  have hD : Measurable D := by unfold D weight; fun_prop
  ext A hA
  let M : E→ℝ≥0∞ := A.indicator (fun _=>1)
  have hm : Measurable M := measurable_const.indicator hA
  let f : E×E→ℝ≥0∞ := fun q=>D q.1*M q.2
  have hf : Measurable f := (hD.comp measurable_fst).mul (hm.comp measurable_snd)
  have hΓ : Measurable (fun z : E×E=>f (z.1+Real.sqrt t • z.2,z.1)) := hf.comp (by fun_prop)
  have hobs (y : E) :
     (∫⁻ a,f (y,a) ∂(ColdStartV13.GaussianConvolution.posterior ρ (Real.sqrt t) y))=D y*κ y A := by
    change (∫⁻ a,D y*M a ∂(ColdStartV13.GaussianConvolution.posterior ρ (Real.sqrt t) y))=_
    rw [←ColdStartV13.GaussianPosterior.posteriorKernel_apply ρ (Real.sqrt t),
      lintegral_const_mul _ hm]
    dsimp only [M]
    rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ,one_mul]
  change (κ ∘ₘ posterior P v x) A=posterior ρ (t+v) x A
  rw [Measure.bind_apply hA κ.aemeasurable,posterior_density P x hv,
    lintegral_withDensity_eq_lintegral_mul _ hD (κ.measurable_coe hA),
    posterior_density ρ x (add_pos ht hv),withDensity_apply _ hA]
  calc
    _ = ∫⁻ y,∫⁻ a,f (y,a) ∂(ColdStartV13.GaussianConvolution.posterior ρ (Real.sqrt t) y) ∂P :=
      lintegral_congr (fun y=>(hobs y).symm)
    _ = ∫⁻ z,f (z.1+Real.sqrt t • z.2,z.1) ∂(ρ.prod (stdGaussian E)) :=
      gaussian_posterior_lintegral_joint ρ ht hf
    _ = ∫⁻ a,∫⁻ z,D (a+Real.sqrt t • z)*M a ∂(stdGaussian E) ∂ρ := by
      rw [lintegral_prod _ hΓ.aemeasurable]
    _ = ∫⁻ a,U a*M a ∂ρ := by
      apply lintegral_congr
      intro a
      have ha : Measurable (fun z : E=>D (a+Real.sqrt t • z)) := hD.comp (by fun_prop)
      rw [lintegral_mul_const _ ha,averaged_weight ρ x a ht hv]
    _ = _ := by
      have e (a : E) : U a*M a=A.indicator U a := by
        by_cases ha : a∈A <;> simp [M,ha]
      simp_rw [e]
      rw [lintegral_indicator hA]

#print axioms averaged_weight
#print axioms posterior_comp_heat
end
end ColdStartV13.VisitMeanForceCenterBayesCompose
