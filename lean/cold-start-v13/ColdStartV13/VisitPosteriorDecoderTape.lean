import ColdStartV13.VisitPosteriorDecoderMoment
import ColdStartV13.PosteriorCore
import ColdStartV13.ModerateDecoderGaussian
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

namespace ColdStartV13.VisitPosteriorDecoderTape
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.HeatEquation ColdStartV13.GibbsCurvature
open ColdStartV13.VisitPosteriorDecoderMoment
open ColdStartV13.GaussianPosterior ColdStartV13.ModerateDecoderGaussian ColdStartV13.TVTransfer
open scoped NNReal ProbabilityTheory
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Coupling on the chronological tape: preserve every tape coordinate
and extend it by one fresh draw from the selected normalized leaf posterior.
The radius is fixed by the deterministic decoder output chronology. -/
def leafTape (μ : Measure Ω) (prior : Measure E) [IsProbabilityMeasure prior]
    (r : ℝ) {y : Ω → E} (hy : Measurable y) : Measure (Ω × E) :=
  μ ⊗ₘ (posteriorKernel prior r).comap y hy

theorem leafTape_fst (μ : Measure Ω) [SFinite μ]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {r : ℝ} (hr : 0 < r) {y : Ω → E} (hy : Measurable y) :
    (leafTape μ prior r hy).fst = μ := by
  let : IsMarkovKernel (posteriorKernel prior r) := posteriorKernel_markov prior hr
  exact Measure.fst_compProd _ _

/-- The second marginal is the true posterior mixture, not a
replacement by the posterior mean. -/
theorem leafTape_snd (μ : Measure Ω) [SFinite μ]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {r : ℝ} (hr : 0 < r) {y : Ω → E} (hy : Measurable y) :
    (leafTape μ prior r hy).snd = posteriorKernel prior r ∘ₘ μ.map y := by
  let : IsMarkovKernel (posteriorKernel prior r) := posteriorKernel_markov prior hr
  unfold leafTape
  rw [Measure.snd_compProd]
  ext s hs
  rw [Measure.bind_apply hs (by fun_prop),Measure.bind_apply hs (by fun_prop),lintegral_map]
  · rfl
  · exact Kernel.measurable_coe _ hs
  · exact hy

/-- Push the chronological tape coupling to the terminal space. Its
first coordinate is precisely the executed point selected on that tape. -/
theorem leafTape_terminal_marginals (μ : Measure Ω) [SFinite μ]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {r : ℝ} (hr : 0 < r) {y z : Ω → E} (hy : Measurable y) (hz : Measurable z) :
    let γ := (leafTape μ prior r hy).map (fun p : Ω × E => (z p.1,p.2))
    γ.fst = μ.map z ∧ γ.snd = posteriorKernel prior r ∘ₘ μ.map y := by
  let θ := leafTape μ prior r hy
  let f := fun p : Ω × E => (z p.1,p.2)
  have hf : Measurable f := (hz.comp measurable_fst).prodMk measurable_snd
  constructor
  · change (θ.map f).map Prod.fst = μ.map z
    rw [Measure.map_map measurable_fst hf]
    change θ.map (z ∘ Prod.fst) = _
    rw [← Measure.map_map hz measurable_fst]
    exact congrArg (fun ν => Measure.map z ν) (leafTape_fst μ prior hr hy)
  · change (θ.map f).map Prod.snd = _
    rw [Measure.map_map measurable_snd hf]
    exact leafTape_snd μ prior hr hy

/-- Lift the exact leaf RMS using the genuine normalized posterior kernel.
The tape may already be conditioned on past observations; there is no
independence hypothesis about the selected center or the executed point. -/
theorem decoder_leafTape_squared_error (μ : Measure Ω) [IsFiniteMeasure μ]
    {U : E → ℝ} {L : ℝ≥0}
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (fderiv ℝ U))
    (hmono : ∀ x y, 0 ≤ (fderiv ℝ U x-fderiv ℝ U y) (x-y))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) {y z : Ω → E} (hy : Measurable y) (hz : Measurable z)
    {B : Ω → ℝ} (hB : MemLp B 2 μ)
    (hEnv : ∀ᵐ ω ∂μ, ‖y ω-z ω‖ + (r*√(Module.finrank ℝ E : ℝ)+
        r^2*‖fderiv ℝ (potential (gibbs U) (r^2)) (y ω)‖) ≤ B ω) :
    letI : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
    let γ := leafTape μ (gibbs U) r hy
    MemLp (fun w : Ω × E => w.2-z w.1) 2 γ ∧
      (∫ w, ‖w.2-z w.1‖^2 ∂γ) ≤ ∫ ω, ‖B ω‖^2 ∂μ := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let κ := (posteriorKernel (gibbs U) r).comap y hy
  let : IsMarkovKernel (posteriorKernel (gibbs U) r) := posteriorKernel_markov (gibbs U) hr
  let γ := leafTape μ (gibbs U) r hy
  let g := fun w : Ω × E => w.2-z w.1
  let f := fun w : Ω × E => ‖g w‖^2
  have hg : Measurable g := measurable_snd.sub (hz.comp measurable_fst)
  have hf : Measurable f := hg.norm.pow_const 2
  have hFiber (ω : Ω) : MemLp (fun a : E => a-z ω) 2 (κ ω) ∧
      √(∫ a, f (ω,a) ∂κ ω) ≤ ‖y ω-z ω‖ + (r*√(Module.finrank ℝ E : ℝ)+
        r^2*‖fderiv ℝ (potential (gibbs U) (r^2)) (y ω)‖) := by
    change _ ∧ √(∫ a, f (ω,a) ∂posteriorKernel (gibbs U) r (y ω)) ≤ _
    change MemLp (fun a : E => a-z ω) 2 (posteriorKernel (gibbs U) r (y ω)) ∧ _ 
    rw [posteriorKernel_apply]
    exact terminal_point_posterior_rms hU hLip hmono hi hr (y ω) (z ω)
  have hI (ω : Ω) : Integrable (fun a => f (ω,a)) (κ ω) :=
    (memLp_two_iff_integrable_sq_norm (hFiber ω).1.aestronglyMeasurable).1 (hFiber ω).1
  have hNN (ω : Ω) : 0 ≤ ∫ a, f (ω,a) ∂κ ω :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hEst : ∀ᵐ ω ∂μ, (∫ a, f (ω,a) ∂κ ω) ≤ ‖B ω‖^2 := by
    filter_upwards [hEnv] with ω hω
    have h := (hFiber ω).2.trans (hω.trans (le_abs_self _))
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    simpa only [Real.sq_sqrt (hNN ω),Real.norm_eq_abs] using hs
  have hB₂ := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).1 hB
  have hfInt : Integrable (fun ω => ∫ a, f (ω,a) ∂κ ω) μ :=
    hB₂.mono' (hf.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable)
      (hEst.mono fun ω hω => by rwa [Real.norm_eq_abs, abs_of_nonneg (hNN ω)])
  have hAll : Integrable f γ := by
    apply (Measure.integrable_compProd_iff hf.stronglyMeasurable.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hI,?_⟩
    simpa only [Real.norm_eq_abs,f,abs_pow,abs_norm] using hfInt
  refine ⟨(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 hAll,?_⟩
  change ∫ a, f a ∂(μ ⊗ₘ κ) ≤ _
  rw [Measure.integral_compProd hAll]
  exact integral_mono_ae hfInt hB₂ hEst

/-- Gaussian smoothing of the real point and the true posterior mixture,
with the factor 1/(2s) and no loss from conditioning the tape. -/
theorem decoder_leafTape_smoothed_tv (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U : E → ℝ} {L : ℝ≥0}
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (fderiv ℝ U))
    (hmono : ∀ x y, 0 ≤ (fderiv ℝ U x-fderiv ℝ U y) (x-y))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {y z : Ω → E}
    (hy : Measurable y) (hz : Measurable z) {B : Ω → ℝ} (hB : MemLp B 2 μ)
    (hEnv : ∀ᵐ ω ∂μ, ‖y ω-z ω‖ + (r*√(Module.finrank ℝ E : ℝ)+
        r^2*‖fderiv ℝ (potential (gibbs U) (r^2)) (y ω)‖) ≤ B ω) :
    letI : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
    eventTV (smooth (μ.map z) s) (smooth (posteriorKernel (gibbs U) r ∘ₘ μ.map y) s)
      ≤ √(∫ ω, ‖B ω‖^2 ∂μ)/(2*s) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let κ := (posteriorKernel (gibbs U) r).comap y hy
  let : IsMarkovKernel (posteriorKernel (gibbs U) r) := posteriorKernel_markov (gibbs U) hr
  let γ := leafTape μ (gibbs U) r hy
  let : IsProbabilityMeasure γ := by change IsProbabilityMeasure (μ ⊗ₘ κ); infer_instance
  obtain ⟨hL,hc⟩ := decoder_leafTape_squared_error μ hU hLip hmono hi hr hy hz hB hEnv
  let a := fun w : Ω × E => z w.1
  have ha : Measurable a := hz.comp measurable_fst
  have hI : Integrable (fun w : Ω × E => ‖a w-w.2‖^2) γ := by
    simp_rw [norm_sub_rev (a _)]
    exact (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL
  have hA : γ.map a = μ.map z := by
    change γ.map (z ∘ Prod.fst) = _
    rw [← Measure.map_map hz measurable_fst]
    exact congrArg (fun ν => Measure.map z ν) (leafTape_fst μ (gibbs U) hr hy)
  have hB' : γ.map Prod.snd = posteriorKernel (gibbs U) r ∘ₘ μ.map y :=
    leafTape_snd μ (gibbs U) hr hy
  have ht := gaussian_coupled_smoothing γ a Prod.snd ha measurable_snd hs hI
  rw [hA,hB'] at ht
  refine ht.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by positivity))
  simpa only [norm_sub_rev (a _)] using hc


end
end ColdStartV13.VisitPosteriorDecoderTape
