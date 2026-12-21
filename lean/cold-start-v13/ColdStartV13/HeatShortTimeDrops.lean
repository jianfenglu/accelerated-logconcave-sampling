import ColdStartV13.HeatLawSemigroup
import ColdStartV13.HeatFisherLimit
import ColdStartV13.HeatPosteriorGibbsLSI

/-!
# Both short-time heat drops at arbitrary positive base time

Heat regularization itself puts both priors into the proved smooth-density
posterior domain, even when neither original prior has a second moment.
At a positive base time the exact two-sided finite difference now applies
with lower curvature h/(1+ht), and in particular implies decreasing Fisher.
-/

namespace ColdStartV13.HeatShortTimeDrops

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatEntropyDrop ColdStartV13.HeatPosteriorUpper
open ColdStartV13.HeatPosteriorGibbsLSI ColdStartV13.HeatPosteriorLowerOnly
open ColdStartV13.HeatPositiveCurvatureDeBruijn ColdStartV13.HeatLawSemigroup
open ColdStartV13.RelativeDeBruijn
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "checked_heat_private%" ns:ident nm:ident : term => do
  let mod := `ColdStartV13 ++ ns.getId
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

/-- Positive-time heat is the genuinely normalized Gibbs law of its
actual Gaussian convolution density, not an arbitrary representative. -/
theorem heatLaw_eq_gibbs_smoothed (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0 < t) :
    let U := smoothedPotential p (Real.sqrt t)
    Integrable (fun x => Real.exp (-U x)) (volume : Measure E) ∧
      heatLaw p t = gibbs U := by
  let U := smoothedPotential p (Real.sqrt t)
  have hU : U = fun x => -Real.log (density p t x) :=
    ((checked_heat_private% HeatPositiveCurvatureDeBruijn actual_negLogDensity_eq) p ht).symm
  have hD := gaussian_density_contDiff_pos p ht
  have hE : (fun x => Real.exp (-U x)) = density p t := by
    funext x
    rw [hU]
    change Real.exp (-(-Real.log (density p t x))) = density p t x
    rw [neg_neg,Real.exp_log (hD.2 x)]
  have hI := density_integrable_volume p ht
  let : IsProbabilityMeasure (heatLaw p t) := isProbabilityMeasure_heatLaw p t
  have hm : (∫ x, density p t x ∂(volume : Measure E)) = 1 := by
    have hh := measure_univ (μ:=heatLaw p t)
    rw [heatLaw_eq_densityLaw p ht,densityLaw,withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal hI
        (Eventually.of_forall fun x => (hD.2 x).le)] at hh
    have hh' := congrArg ENNReal.toReal hh
    exact (ENNReal.toReal_ofReal (integral_nonneg (fun x => (hD.2 x).le))).symm.trans
      (hh'.trans ENNReal.toReal_one)
  refine ⟨hE.symm ▸ hI,?_⟩
  unfold gibbs Measure.tilted
  rw [hE,hm,heatLaw_eq_densityLaw p ht,densityLaw]
  simp only [div_one]
  change volume.withDensity (fun x => ENNReal.ofReal (density p t x)) =
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))
  simp only [congrFun hE]

/-- Exact Fisher conversion for the two Gaussian-smoothed Gibbs priors. -/
theorem gibbsFisher_smoothed_eq_observed (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {t : ℝ} (ht : 0 < t) :
    let U := smoothedPotential p (Real.sqrt t)
    let V := smoothedPotential q (Real.sqrt t)
    gibbsFisher U V (gibbs U) = observedFisher p q (Real.sqrt t) := by
  intro U V
  have hU := (heatLaw_eq_gibbs_smoothed p ht).2
  rw [← hU]
  unfold gibbsFisher observedFisher gibbsLogRatio
  have hU' := (smoothedPotential_contDiff p (Real.sqrt_pos.mpr ht)).differentiable (by norm_num)
  have hV' := (smoothedPotential_contDiff q (Real.sqrt_pos.mpr ht)).differentiable (by norm_num)
  have he (x : E) : fderiv ℝ (fun x => V x-U x + (Real.log (partition V)-Real.log (partition U))) x =
      fderiv ℝ V x-fderiv ℝ U x := by
    rw [fderiv_add_const,fderiv_fun_sub (hV' x) (hU' x)]
  simp_rw [he,observedLaw_eq_map,heatLaw]
  rfl

/-- The actual short-time dissipation contains no hidden original moment
assumption. The positive-time output Fisher is necessarily decreasing. -/
theorem ct_heat_shortTime_drops [Nontrivial E] (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h t s : ℝ}
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W)
    (ht : 0 < t) (hs : 0 < s) (hK : klDiv p (gibbs W) ≠ ∞) :
    let q := gibbs W
    let a := h/(1+h*t)
    let D := fun v => (klDiv (heatLaw p v) (heatLaw q v)).toReal
    (1+a*s)*s/2*relativeFisher p q (t+s) ≤ D t-D (t+s) ∧
      D t-D (t+s) ≤ s/(2*(1+a*s))*relativeFisher p q t := by
  intro q a D
  let : IsProbabilityMeasure q := gibbs_probability hIW
  let P := heatLaw p t
  let Q := heatLaw q t
  let U := smoothedPotential p (Real.sqrt t)
  let V := smoothedPotential q (Real.sqrt t)
  have hP : P = gibbs U := (heatLaw_eq_gibbs_smoothed p ht).2
  have hQ : Q = gibbs V := (heatLaw_eq_gibbs_smoothed q ht).2
  have hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E) :=
    (heatLaw_eq_gibbs_smoothed p ht).1
  have hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E) :=
    (heatLaw_eq_gibbs_smoothed q ht).1
  let : IsProbabilityMeasure P := isProbabilityMeasure_heatLaw p t
  let : IsProbabilityMeasure Q := isProbabilityMeasure_heatLaw q t
  have hUC := smoothedPotential_contDiff p (Real.sqrt_pos.mpr ht)
  have hVC := smoothedPotential_contDiff q (Real.sqrt_pos.mpr ht)
  have hCovL := smoothed_gibbs_hessian_lowerOnly hW hIW hh hsc (Real.sqrt_pos.mpr ht)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hH : ColdStartV13.CurvatureBridge.HessianBounds V a (t⁻¹) := by
    intro x u
    constructor
    · simpa only [Real.sq_sqrt ht.le] using hCovL x u
    · have hv := posterior_hessian_eq q (Real.sqrt_pos.mpr ht) x u u
      rw [real_inner_self_eq_norm_sq,Real.sq_sqrt ht.le] at hv
      change fderiv ℝ (fderiv ℝ V) x u u ≤ _
      rw [hv]
      exact sub_le_self _ (by
        apply mul_nonneg (by positivity)
        exact covarianceBilin_self_nonneg u)
  have hVS : StrongConvexOn univ a V :=
    (checked_heat_private% GibbsLowerCurvatureTransport strongConvex_of_hessian) hVC hH
  have hK' : klDiv P Q ≠ ∞ := ne_of_lt ((heatLaw_klDiv_le p q t).trans_lt hK.lt_top)
  have hK'' : klDiv (gibbs U) (gibbs V) ≠ ∞ := by rwa [← hP,← hQ]
  have hObs : gibbsFisher U V (gibbs U) = observedFisher p q (Real.sqrt t) :=
    gibbsFisher_smoothed_eq_observed p q ht
  have hFi : gibbsFisher U V (gibbs U) ≠ ∞ := by
    rw [hObs]
    exact (ct_heat_lowerOnly p hW hIW hh hsc ht hK).1
  have hUp := ct_heat_upper_gibbs U V (hUC.of_le (by norm_num)) (hVC.of_le (by norm_num))
    hIU hIV ha hs hVS hK'' hFi
  rw [hObs,observedFisher_eq_heatFisher p q ht,← hP,← hQ] at hUp
  have hLL := (ct_heat_lowerOnly P hVC.continuous hIV ha hVS hs (by rwa [← hQ])).2
  rw [← hQ,observedFisher_eq_heatFisher P Q hs] at hLL
  have hPS : heatLaw P s = heatLaw p (t+s) := heatLaw_add p ht.le hs.le
  have hQS : heatLaw Q s = heatLaw q (t+s) := heatLaw_add q ht.le hs.le
  have hFRel : relativeFisher P Q s = relativeFisher p q (t+s) := by
    have hhP := (heatLaw_eq_densityLaw P hs).symm.trans (hPS.trans (heatLaw_eq_densityLaw p (by positivity)))
    have hhQ := (heatLaw_eq_densityLaw Q hs).symm.trans (hQS.trans (heatLaw_eq_densityLaw q (by positivity)))
    -- The equal heat laws have the identical continuous positive densities.
    have hpD := gaussian_density_contDiff_pos P hs
    have hqD := gaussian_density_contDiff_pos Q hs
    have hpD' := gaussian_density_contDiff_pos p (show 0 < t+s by positivity)
    have hqD' := gaussian_density_contDiff_pos q (show 0 < t+s by positivity)
    have hDensity {g f : E → ℝ} (hf : Continuous f) (hg : Continuous g)
        (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
        (he : densityLaw volume f = densityLaw volume g) : f = g := by
      have he' := withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
        hg.measurable.ennreal_ofReal.aemeasurable |>.mp he
      apply hf.ae_eq_iff_eq volume hg |>.mp
      filter_upwards [he'] with x hx
      exact (ENNReal.ofReal_eq_ofReal_iff (hf₀ x) (hg₀ x)).mp hx
    have hdp := hDensity hpD.1.continuous hpD'.1.continuous (fun x => (hpD.2 x).le)
      (fun x => (hpD'.2 x).le) hhP
    have hdq := hDensity hqD.1.continuous hqD'.1.continuous (fun x => (hqD.2 x).le)
      (fun x => (hqD'.2 x).le) hhQ
    rw [relativeFisher,relativeFisher,hPS,hdp,hdq]
  rw [hFRel,hPS,hQS] at hLL
  rw [hPS,hQS] at hUp
  exact ⟨hLL,hUp⟩

end
end ColdStartV13.HeatShortTimeDrops
