import ColdStartV13.HeatEndpoint
import ColdStartV13.HeatEntropyDrop
import ColdStartV13.GibbsCurvature
import ColdStartV13.GaussianGibbsIBP

/-!
# Posterior entropy and the upper heat dissipation reduction

The fixed-time KL chain rule gives the exact loss as an average posterior
divergence. For two Gibbs priors the common Gaussian likelihood cancels
from the input relative score. Averaging its posterior energy recovers the
prior energy with no loss. Thus the only analytic input to the upper bound
is the entropy–Fisher inequality at the exact posterior curvature.
-/

namespace ColdStartV13.HeatPosteriorUpper

open MeasureTheory InformationTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianConvolution
open ColdStartV13.HeatEntropyDrop ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.GibbsCurvature
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The particular posterior divergence appearing in v13 Eq. (ct-heat). -/
def meanPosteriorKL (p q : Measure E) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, klDiv (posterior p (Real.sqrt v) y) (posterior q (Real.sqrt v) y) ∂heatLaw p v

theorem heatLaw_klDiv_add_meanPosteriorKL (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {v : ℝ} (hv : 0 < v) :
    klDiv p q = klDiv (heatLaw p v) (heatLaw q v) + meanPosteriorKL p q v := by
  simpa only [observedLaw_eq_map, heatLaw, meanPosteriorKL] using
    klDiv_eq_observed_add_posterior p q (Real.sqrt_pos.mpr hv)

/-- The actual mean posterior relative entropy equals the real entropy drop.
Both terms of the conditional chain rule are finite if the input KL is. -/
theorem meanPosteriorKL_eq_drop (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {v : ℝ} (hv : 0 < v)
    (hfin : klDiv p q ≠ ∞) :
    meanPosteriorKL p q v ≠ ∞ ∧
      (meanPosteriorKL p q v).toReal =
        (klDiv p q).toReal - (klDiv (heatLaw p v) (heatLaw q v)).toReal := by
  have hD := heatLaw_klDiv_add_meanPosteriorKL p q hv
  have hA : klDiv (heatLaw p v) (heatLaw q v) ≠ ∞ :=
    ne_of_lt ((heatLaw_klDiv_le p q v).trans_lt hfin.lt_top)
  have hB : meanPosteriorKL p q v ≠ ∞ := by
    intro hB
    exact hfin (by simpa [hB] using hD)
  refine ⟨hB, ?_⟩
  have hr := congrArg ENNReal.toReal hD
  rw [ENNReal.toReal_add hA hB] at hr
  linarith only [hr]

/-- Tower property for a fixed nonnegative measurable statistic of the latent
variable, using the concrete Gaussian posterior and its observation law. -/
theorem posterior_lintegral_tower (p : Measure E) [IsProbabilityMeasure p]
    {v : ℝ} (hv : 0 < v) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, ∫⁻ x, f x ∂(posterior p (Real.sqrt v) y) ∂(heatLaw p v)) = ∫⁻ x, f x ∂p := by
  let r := Real.sqrt v
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  have ho : heatLaw p v = (observationJoint p r).fst := (observedLaw_eq_map p r).symm
  have : IsProbabilityMeasure ((observationJoint p r).fst) := by
    rw [← ho]
    exact isProbabilityMeasure_heatLaw p v
  change (∫⁻ y, ∫⁻ x, f x ∂(posterior p r y) ∂(heatLaw p v)) = _
  simp_rw [← posteriorKernel_apply p r]
  rw [ho]
  calc (∫⁻ y, ∫⁻ x, f x ∂(posteriorKernel p r y) ∂((observationJoint p r).fst)) =
        ∫⁻ z : E × E, f z.2 ∂((observationJoint p r).fst ⊗ₘ posteriorKernel p r) :=
      (Measure.lintegral_compProd (f:=fun z : E × E => f z.2)
        (hf.comp measurable_snd)).symm
    _ = ∫⁻ x, f x ∂p := by
      rw [← observationJoint_disintegrates_fst p hr]
      unfold observationJoint
      rw [lintegral_map (f:=fun z : E × E => f z.2) (hf.comp measurable_snd) (by fun_prop)]
      change (∫⁻ z : E × E, f z.1 ∂(p.prod (stdGaussian E))) = _
      have he := (lintegral_map (μ:=p.prod (stdGaussian E)) hf measurable_fst).symm
      simpa using he

/-- A posterior-wise entropy/energy bound passes through the true Gaussian
disintegration with exactly the same constant. -/
theorem meanPosteriorKL_le_of_pointwise (p q : Measure E) [IsProbabilityMeasure p]
    {v : ℝ} (hv : 0 < v) {f : E → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞)
    (hCond : ∀ y, klDiv (posterior p (Real.sqrt v) y) (posterior q (Real.sqrt v) y) ≤
      c * ∫⁻ x, f x ∂(posterior p (Real.sqrt v) y)) :
    meanPosteriorKL p q v ≤ c * ∫⁻ x, f x ∂p := by
  let r := Real.sqrt v
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  calc meanPosteriorKL p q v ≤ ∫⁻ y, c * (∫⁻ x, f x ∂(posterior p r y)) ∂(heatLaw p v) :=
        lintegral_mono hCond
    _ = c * ∫⁻ y, ∫⁻ x, f x ∂(posterior p r y) ∂(heatLaw p v) := by
        simp_rw [← posteriorKernel_apply p r]
        exact lintegral_const_mul c hf.lintegral_kernel
    _ = c * ∫⁻ x, f x ∂p := by rw [posterior_lintegral_tower p hv hf]

/-- The smooth representative of the Gibbs log-likelihood ratio. Its equality
with the canonical RN log is proved a.e.; an arbitrary RN version is never
differentiated. -/
def gibbsLogRatio (U V : E → ℝ) (x : E) : ℝ :=
  V x - U x + (Real.log (partition V) - Real.log (partition U))

theorem gibbsLogRatio_ae (U V : E → ℝ)
    (hU : Continuous U) (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E)) :
    llr (gibbs U) (gibbs V) =ᵐ[gibbs U] gibbsLogRatio U V := by
  have hu : (gibbs U) ≪ (volume : Measure E) := tilted_absolutelyContinuous _ _
  have hv : (volume : Measure E) ≪ gibbs V := absolutelyContinuous_tilted hIV
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  have h₁ := llr_tilted_left (μ:=(volume : Measure E)) (ν:=gibbs V)
    (f:=fun x => -U x) hv hIU hU.neg.aemeasurable
  have h₂ := llr_tilted_right (μ:=(volume : Measure E)) (ν:=(volume : Measure E))
    (f:=fun x => -V x) Measure.AbsolutelyContinuous.rfl hIV
  filter_upwards [hu h₁, hu h₂, hu (llr_self volume)] with x hx₁ hx₂ hx₃
  change llr (gibbs U) (gibbs V) x =
    V x - U x + (Real.log (partition V) - Real.log (partition U))
  change llr (gibbs U) (gibbs V) x =
    -U x - Real.log (partition U) + llr volume (gibbs V) x at hx₁
  change llr volume (gibbs V) x =
    -(-V x) + Real.log (partition V) + llr volume volume x at hx₂
  rw [hx₁, hx₂, hx₃]
  simp only [Pi.zero_apply]
  ring

/-- The exact negative log posterior potential up to its normalizing constant. -/
def posteriorPotential (U : E → ℝ) (v : ℝ) (y : E) (x : E) : ℝ :=
  U x + (v⁻¹/2) * ‖x-y‖^2

theorem posterior_eq_gibbs_potential (U : E → ℝ)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) (y : E) :
    posterior (gibbs U) (Real.sqrt v) y = gibbs (posteriorPotential U v y) := by
  have he := GaussianGibbsIBP.posterior_eq_gibbs_precision U hIU (Real.sqrt v) y
  rw [Real.sq_sqrt hv.le] at he
  exact he

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem posteriorPotential_contDiff (U : E → ℝ) (hU : ContDiff ℝ 1 U) (v : ℝ) (y : E) :
    ContDiff ℝ 1 (posteriorPotential U v y) :=
  hU.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)))

theorem posteriorPotential_integrable (U : E → ℝ) (hU : ContDiff ℝ 1 U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) (y : E) :
    Integrable (fun x => Real.exp (-(posteriorPotential U v y x))) (volume : Measure E) := by
  refine hIU.mono' (posteriorPotential_contDiff U hU v y).continuous.neg.rexp.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (le_add_of_nonneg_right (by positivity : 0 ≤ (v⁻¹/2) * ‖x-y‖^2))

/-- The actual conditional RN log has the smooth Gibbs representative with
the same quadratic likelihood on both sides. -/
theorem posterior_logRatio_ae (U V : E → ℝ) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) (y : E) :
    llr (posterior (gibbs U) (Real.sqrt v) y) (posterior (gibbs V) (Real.sqrt v) y) =ᵐ[
        posterior (gibbs U) (Real.sqrt v) y]
      gibbsLogRatio (posteriorPotential U v y) (posteriorPotential V v y) := by
  rw [posterior_eq_gibbs_potential U hIU hv y, posterior_eq_gibbs_potential V hIV hv y]
  exact gibbsLogRatio_ae _ _ (posteriorPotential_contDiff U hU v y).continuous
    (posteriorPotential_integrable U hU hIU hv y) (posteriorPotential_integrable V hV hIV hv y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem posteriorPotential_strongConvexOn (V : E → ℝ) {h : ℝ}
    (hV : StrongConvexOn (univ : Set E) h V) (v : ℝ) (y : E) :
    StrongConvexOn (univ : Set E) (h + v⁻¹) (posteriorPotential V v y) := by
  rw [strongConvexOn_iff_convex] at hV ⊢
  let L : E →L[ℝ] ℝ := (-v⁻¹) • innerSL ℝ y
  have hL := (L.toLinearMap.convexOn (s := (univ : Set E)) convex_univ).add_const
    ((v⁻¹/2) * ‖y‖^2)
  have his : (fun x => posteriorPotential V v y x - (h+v⁻¹)/2*‖x‖^2) =
      (fun x => V x - h/2*‖x‖^2) + (fun x => L x + (v⁻¹/2)*‖y‖^2) := by
    funext x
    simp only [posteriorPotential, L, Pi.add_apply, norm_sub_sq_real, smul_apply,
      smul_eq_mul, innerSL_apply_apply]
    rw [real_inner_comm x y]
    ring
  rw [his]
  exact hV.add hL

/-- Pointwise cancellation of the shared likelihood and the two normalization
constants, at the level of the differentiable log-ratio representatives. -/
theorem fderiv_posterior_logRatio_eq (U V : E → ℝ) (v : ℝ) (x y : E) :
    fderiv ℝ (gibbsLogRatio (posteriorPotential U v y) (posteriorPotential V v y)) x =
      fderiv ℝ (gibbsLogRatio U V) x := by
  let A := posteriorPotential U v y
  let B := posteriorPotential V v y
  change fderiv ℝ (fun z => B z - A z + (Real.log (partition B) - Real.log (partition A))) x =
    fderiv ℝ (fun z => V z - U z + (Real.log (partition V) - Real.log (partition U))) x
  rw [fderiv_add_const, fderiv_add_const]
  congr 1
  funext x
  unfold A B posteriorPotential
  ring

/-- Relative Fisher energy of a Gibbs log-ratio under any law. -/
def gibbsFisher (U V : E → ℝ) (μ : Measure E) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (gibbsLogRatio U V) x‖^2) ∂μ

private theorem measurable_scoreEnergy (U V : E → ℝ) (hU : ContDiff ℝ 1 U)
    (hV : ContDiff ℝ 1 V) :
    Measurable (fun x => ENNReal.ofReal (‖fderiv ℝ (gibbsLogRatio U V) x‖^2)) := by
  have hUV : ContDiff ℝ 1 (gibbsLogRatio U V) := (hV.sub hU).add contDiff_const
  exact (((hUV.fderiv_right (m:=0) (by norm_num)).continuous.norm.pow 2).measurable).ennreal_ofReal

/-- Translation of the extended-valued energy into the paper's real integral.
Use finiteness in the upper dissipation result so the energy is genuine. -/
theorem gibbsFisher_toReal (U V : E → ℝ) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (μ : Measure E) :
    (gibbsFisher U V μ).toReal = ∫ x, ‖fderiv ℝ (gibbsLogRatio U V) x‖^2 ∂μ := by
  have hUV : ContDiff ℝ 1 (gibbsLogRatio U V) := (hV.sub hU).add contDiff_const
  exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (((hUV.fderiv_right (m:=0) (by norm_num)).continuous.norm.pow 2).aestronglyMeasurable)).symm

/-- Conditional Fisher information of two true Gaussian posteriors averages
back to the exact input Fisher information. -/
theorem gibbsFisher_posterior_tower (U V : E → ℝ) (hU : ContDiff ℝ 1 U)
    (hV : ContDiff ℝ 1 V) (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) :
    (∫⁻ y, gibbsFisher (posteriorPotential U v y) (posteriorPotential V v y)
        (posterior (gibbs U) (Real.sqrt v) y) ∂(heatLaw (gibbs U) v)) =
      gibbsFisher U V (gibbs U) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  simp_rw [gibbsFisher, fderiv_posterior_logRatio_eq]
  exact posterior_lintegral_tower (gibbs U) hv (measurable_scoreEnergy U V hU hV)

variable (E) in
/-- The analytic log-Sobolev input, stated only for genuine Gibbs laws and
their exact smooth log-likelihood ratio. This is a proposition to be supplied
by a separate proof, not an axiom or an asserted result in this file. -/
def GibbsEntropyFisherPrinciple : Prop :=
  ∀ (U V : E → ℝ) (m : ℝ), 0 < m →
    ContDiff ℝ 1 U → ContDiff ℝ 1 V →
    Integrable (fun x => Real.exp (-U x)) (volume : Measure E) →
    Integrable (fun x => Real.exp (-V x)) (volume : Measure E) →
    StrongConvexOn (univ : Set E) m V →
    klDiv (gibbs U) (gibbs V) ≤ ENNReal.ofReal (1/(2*m)) * gibbsFisher U V (gibbs U)

/-- The exact coefficient in v13, after integrating the posterior-wise
entropy/Fisher inequality at curvature h+1/v. The coefficient is not assumed,
and the prior measures, conditional laws, scores and their tower are concrete. -/
theorem meanPosteriorKL_le_gibbsFisher_of_LSI (LSI : GibbsEntropyFisherPrinciple E)
    (U V : E → ℝ) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {h v : ℝ} (hh : 0 ≤ h) (hv : 0 < v) (hcurv : StrongConvexOn (univ : Set E) h V) :
    meanPosteriorKL (gibbs U) (gibbs V) v ≤
      ENNReal.ofReal (v/(2*(1+h*v))) * gibbsFisher U V (gibbs U) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  have hc : 0 < h+v⁻¹ := add_pos_of_nonneg_of_pos hh (inv_pos.mpr hv)
  have hden : 0 < 1+h*v := by positivity
  have hcoef : 1/(2*(h+v⁻¹)) = v/(2*(1+h*v)) := by
    field_simp [hv.ne', hc.ne', hden.ne']
    ring
  refine meanPosteriorKL_le_of_pointwise (gibbs U) (gibbs V) hv
    (measurable_scoreEnergy U V hU hV) _ (fun y => ?_)
  have hLSI := LSI (posteriorPotential U v y) (posteriorPotential V v y)
    (h+v⁻¹) hc (posteriorPotential_contDiff U hU v y) (posteriorPotential_contDiff V hV v y)
    (posteriorPotential_integrable U hU hIU hv y)
    (posteriorPotential_integrable V hV hIV hv y)
    (posteriorPotential_strongConvexOn V hcurv v y)
  rw [← posterior_eq_gibbs_potential U hIU hv y, ← posterior_eq_gibbs_potential V hIV hv y,
    hcoef, gibbsFisher] at hLSI
  simpa only [fderiv_posterior_logRatio_eq] using hLSI

/-- The upper inequality of v13 Eq. (ct-heat), conditional only on the
separately stated analytic Gibbs entropy–Fisher principle. -/
theorem ct_heat_upper_of_LSI (LSI : GibbsEntropyFisherPrinciple E)
    (U V : E → ℝ) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {h v : ℝ} (hh : 0 ≤ h) (hv : 0 < v) (hcurv : StrongConvexOn (univ : Set E) h V)
    (hK : klDiv (gibbs U) (gibbs V) ≠ ∞) (hF : gibbsFisher U V (gibbs U) ≠ ∞) :
    (klDiv (gibbs U) (gibbs V)).toReal -
      (klDiv (heatLaw (gibbs U) v) (heatLaw (gibbs V) v)).toReal ≤
        (v/(2*(1+h*v))) * (gibbsFisher U V (gibbs U)).toReal := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  have hbound := meanPosteriorKL_le_gibbsFisher_of_LSI LSI U V hU hV hIU hIV hh hv hcurv
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    (meanPosteriorKL_eq_drop (gibbs U) (gibbs V) hv hK).2] at hr
  exact hr

/-- Both independently verified representations of the same entropy loss:
the conditional posterior KL and the integrated relative Fisher information. -/
theorem meanPosteriorKL_eq_half_integrated_fisher (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 2 p) (hq : MemLp (fun x : E => x) 2 q)
    (hfin : klDiv p q ≠ ∞) {v : ℝ} (hv : 0 < v) :
    (meanPosteriorKL p q v).toReal = (∫ u in 0..v, relativeFisher p q u)/2 :=
  (meanPosteriorKL_eq_drop p q hv hfin).2.trans
    (gaussian_relative_deBruijn_integrated_zero p q hp hq hfin hv).2

end

end ColdStartV13.HeatPosteriorUpper
