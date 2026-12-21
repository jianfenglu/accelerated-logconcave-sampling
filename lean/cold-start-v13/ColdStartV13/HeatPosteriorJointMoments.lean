import ColdStartV13.HeatPosteriorScoreMean

/-!
# Joint moments of the real Gaussian disintegration

Unlike the fixed-statistic tower theorem, the integrand here may
depend on both noisy observation and original position. In particular
the exact global mean square displacement of the posterior from the
observation is the original Gaussian noise second moment.
-/

namespace ColdStartV13.HeatPosteriorJointMoments

open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.GaussianPosterior
open ColdStartV13.GaussianConvolution
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_posterior_lintegral_joint (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0 < t) {f : E×E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, ∫⁻ x, f (y,x) ∂(posterior p (Real.sqrt t) y) ∂(heatLaw p t)) =
      ∫⁻ z, f (z.1+Real.sqrt t • z.2,z.1) ∂(p.prod (stdGaussian E)) := by
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  have ho : heatLaw p t = (observationJoint p r).fst := by
    unfold heatLaw observationJoint Measure.fst
    rw [Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have : IsProbabilityMeasure ((observationJoint p r).fst) := by
    rw [← ho]
    exact isProbabilityMeasure_heatLaw p t
  change (∫⁻ y, ∫⁻ x, f (y,x) ∂(posterior p r y) ∂(heatLaw p t)) = _
  simp_rw [← posteriorKernel_apply p r]
  rw [ho,← Measure.lintegral_compProd hf,← observationJoint_disintegrates_fst p hr]
  unfold observationJoint
  rw [lintegral_map hf (by fun_prop)]

theorem gaussian_posterior_displacement_lintegral (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ y, ∫⁻ x, ENNReal.ofReal (‖x-y‖^2) ∂(posterior p (Real.sqrt t) y) ∂(heatLaw p t)) =
      ENNReal.ofReal t * ∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂(stdGaussian E) := by
  have hh : Measurable (fun z : E×E => ENNReal.ofReal (‖z.2-z.1‖^2)) := by fun_prop
  rw [gaussian_posterior_lintegral_joint p ht hh]
  have hp (z : E×E) :
      ENNReal.ofReal (‖z.1-(z.1+Real.sqrt t • z.2)‖^2) =
        ENNReal.ofReal t*ENNReal.ofReal (‖z.2‖^2) := by
    rw [show z.1-(z.1+Real.sqrt t • z.2)=-(Real.sqrt t • z.2) by abel,
      norm_neg,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt ht.le,
      ENNReal.ofReal_mul ht.le]
  simp_rw [hp]
  rw [lintegral_prod_mul (f:=fun _ : E => ENNReal.ofReal t)
    (g:=fun x : E => ENNReal.ofReal (‖x‖^2)) aemeasurable_const (by fun_prop)]
  simp only [lintegral_const,measure_univ,mul_one]


theorem gaussian_posterior_integral_joint (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0 < t) {f : E×E → ℝ} (hf : Measurable f)
    (hi : Integrable (fun z => f (z.1+Real.sqrt t • z.2,z.1)) (p.prod (stdGaussian E))) :
    (∫ y, ∫ x, f (y,x) ∂(posterior p (Real.sqrt t) y) ∂(heatLaw p t)) =
      ∫ z, f (z.1+Real.sqrt t • z.2,z.1) ∂(p.prod (stdGaussian E)) := by
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  have ho : heatLaw p t = (observationJoint p r).fst := by
    unfold heatLaw observationJoint Measure.fst
    rw [Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have : IsProbabilityMeasure ((observationJoint p r).fst) := by
    rw [← ho]
    exact isProbabilityMeasure_heatLaw p t
  have hI : Integrable f (observationJoint p r) := by
    unfold observationJoint
    exact (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).2 hi
  have hJ := hI
  rw [observationJoint_disintegrates_fst p hr] at hJ
  change (∫ y, ∫ x, f (y,x) ∂(posterior p r y) ∂(heatLaw p t)) = _
  simp_rw [← posteriorKernel_apply p r]
  rw [ho,← Measure.integral_compProd hJ,← observationJoint_disintegrates_fst p hr]
  unfold observationJoint
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem gaussian_posterior_displacement_integral (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0 < t) :
    (∫ y, ∫ x, ‖x-y‖^2 ∂(posterior p (Real.sqrt t) y) ∂(heatLaw p t)) =
      t*(∫ z, ‖z‖^2 ∂(stdGaussian E)) := by
  have hG : MemLp (fun x : E => x) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hGn : Integrable (fun z : E => ‖z‖^2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have h (z : E×E) : ‖z.1-(z.1+Real.sqrt t • z.2)‖^2 = t*‖z.2‖^2 := by
    rw [show z.1-(z.1+Real.sqrt t • z.2)= -(Real.sqrt t • z.2) by abel,
      norm_neg,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt ht.le]
  have hi : Integrable (fun z : E×E => ‖z.1-(z.1+Real.sqrt t • z.2)‖^2) (p.prod (stdGaussian E)) := by
    simp_rw [h]
    exact (hGn.comp_snd p).const_mul t
  have hh : Measurable (fun z : E×E => ‖z.2-z.1‖^2) := by fun_prop
  rw [gaussian_posterior_integral_joint p ht hh hi]
  simp_rw [h]
  rw [integral_const_mul,integral_fun_snd (f:=fun z : E => ‖z‖^2)]
  simp


theorem gaussian_posterior_integral_joint_integrable (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0 < t) {f : E×E → ℝ} (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    (hi : Integrable (fun z => f (z.1+Real.sqrt t • z.2,z.1)) (p.prod (stdGaussian E))) :
    Integrable (fun y => ∫ x, f (y,x) ∂(posterior p (Real.sqrt t) y)) (heatLaw p t) := by
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  have ho : heatLaw p t = (observationJoint p r).fst := by
    unfold heatLaw observationJoint Measure.fst
    rw [Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have : IsProbabilityMeasure ((observationJoint p r).fst) := by
    rw [← ho]
    exact isProbabilityMeasure_heatLaw p t
  have hI : Integrable f (observationJoint p r) := by
    unfold observationJoint
    exact (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).2 hi
  rw [observationJoint_disintegrates_fst p hr] at hI
  change Integrable (fun y => ∫ x, f (y,x) ∂(posterior p r y)) _
  simp_rw [← posteriorKernel_apply p r]
  rw [ho]
  have h := (Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI
  simpa only [Real.norm_of_nonneg (hn _)] using h.2

theorem gaussian_posterior_displacement_integrable (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun y => ∫ x, ‖x-y‖^2 ∂(posterior p (Real.sqrt t) y)) (heatLaw p t) := by
  have hG : MemLp (fun x : E => x) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hGn : Integrable (fun z : E => ‖z‖^2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have h (z : E×E) : ‖z.1-(z.1+Real.sqrt t • z.2)‖^2 = t*‖z.2‖^2 := by
    rw [show z.1-(z.1+Real.sqrt t • z.2)= -(Real.sqrt t • z.2) by abel,
      norm_neg,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt ht.le]
  have hi : Integrable (fun z : E×E => ‖z.1-(z.1+Real.sqrt t • z.2)‖^2) (p.prod (stdGaussian E)) := by
    simp_rw [h]
    exact (hGn.comp_snd p).const_mul t
  have hh : Measurable (fun z : E×E => ‖z.2-z.1‖^2) := by fun_prop
  exact gaussian_posterior_integral_joint_integrable p ht hh (fun _ => sq_nonneg _) hi

end
end ColdStartV13.HeatPosteriorJointMoments
