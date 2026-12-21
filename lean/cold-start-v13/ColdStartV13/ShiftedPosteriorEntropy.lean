import ColdStartV13.HeatPosteriorUpper
import ColdStartV13.HeatPosteriorScoreMean

/-! # Gaussian normalization for the shifted supporting-plane argument

Both conditional distributions are viewed on the same centered Gaussian
carrier after translating the second posterior back by the prescribed
shift. The signed entropy difference is kept exact. -/
namespace ColdStartV13.ShiftedPosteriorEntropy

open MeasureTheory ProbabilityTheory InformationTheory Set InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatPosteriorUpper
open ColdStartV13.HeatEquation ColdStartV13.GaussianConvolution
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def quadratic (v : ℝ) (z x : E) : ℝ := (v⁻¹/2)*‖x-z‖^2

def basePosterior (U : E → ℝ) (v : ℝ) (z x : E) : ℝ := U x + quadratic v z x

def shiftedPosterior (V : E → ℝ) (v : ℝ) (z w x : E) : ℝ := V (x+w)+quadratic v z x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem quadratic_continuous (v : ℝ) (z : E) : Continuous (quadratic v z) := by
  unfold quadratic
  fun_prop

theorem quadratic_integrable {v : ℝ} (hv : 0 < v) (z : E) :
    Integrable (fun x => Real.exp (-quadratic v z x)) (volume : Measure E) := by
  have hh : 0 < (((v⁻¹/2:ℝ) : ℂ)).re := by simpa only [Complex.ofReal_re] using (show 0 < v⁻¹/2 by positivity)
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=E) hh 0 0
  have h := hc.re
  rw [RCLike.re_eq_complex_re] at h
  refine (h.comp_sub_right z).congr ?_
  filter_upwards with x
  simp only [zero_mul,add_zero,quadratic]
  rw [show -((v⁻¹/2:ℝ):ℂ) * (‖x-z‖:ℂ)^2 =
    ((-((v⁻¹/2)*‖x-z‖^2):ℝ):ℂ) by push_cast; ring,Complex.exp_ofReal_re]

theorem basePosterior_integrable {U : E → ℝ} (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) (z : E) :
    Integrable (fun x => Real.exp (-basePosterior U v z x)) (volume : Measure E) := by
  have h : Continuous (fun x => Real.exp (-basePosterior U v z x)) :=
    (hU.add (quadratic_continuous v z)).neg.rexp
  refine hIU.mono' h.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  unfold basePosterior quadratic
  have h0 : 0 ≤ (v⁻¹/2)*‖x-z‖^2 := by positivity
  linarith only [h0]

theorem log_density_gibbs (U : E → ℝ) (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) (z : E) :
    Real.log (density (gibbs U) v z) =
      Real.log (prefactor E v) + Real.log (partition (basePosterior U v z)) -
        Real.log (partition U) := by
  have hc : 0 < prefactor E v := by unfold prefactor; positivity
  have hZ := partition_pos hU hIU
  have hZ' := partition_pos (hU.add (quadratic_continuous v z))
    (basePosterior_integrable hU hIU hv z)
  change 0 < partition (basePosterior U v z) at hZ'
  have hnorm : normalizer (gibbs U) v z = partition (basePosterior U v z)/partition U := by
    unfold normalizer weight gibbs
    rw [integral_exp_tilted]
    unfold partition
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    change -U x + -‖x-z‖^2/(2*v) = -(U x + v⁻¹/2*‖x-z‖^2)
    field_simp [hv.ne']
    ring
  unfold density
  rw [hnorm,Real.log_mul hc.ne' (div_pos hZ' hZ).ne',Real.log_div hZ'.ne' hZ.ne']
  ring

theorem shiftedPartition_eq (V : E → ℝ) (v : ℝ) (z w : E) :
    partition (shiftedPosterior V v z w) = partition (basePosterior V v (z+w)) := by
  unfold partition
  rw [← integral_add_right_eq_self (fun x => Real.exp (-basePosterior V v (z+w) x)) w]
  apply integral_congr_ae
  filter_upwards with x
  unfold shiftedPosterior basePosterior quadratic
  rw [show x+w-(z+w)=x-z by abel]

theorem actual_base_posterior {U : E → ℝ}
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) (z : E) :
    HeatEquation.posterior (gibbs U) v z = gibbs (basePosterior U v z) :=
  HeatPosteriorScoreMean.posterior_eq_precision hi hv z

/-- Translation of the actual shifted reference posterior. -/
theorem actual_shifted_posterior {V : E → ℝ}
    (hi : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) (z w : E) :
    (HeatEquation.posterior (gibbs V) v (z+w)).map (fun x => x-w) =
      gibbs (shiftedPosterior V v z w) := by
  have hm : Measurable (fun x : E => x-w) := measurable_id.sub_const w
  rw [actual_base_posterior hi hv]
  ext s hs
  rw [Measure.map_apply hm hs]
  unfold gibbs
  rw [tilted_apply' _ _ (hm hs), tilted_apply' _ _ hs]
  change (∫⁻ x in (fun x : E => x-w) ⁻¹' s,
      ENNReal.ofReal (Real.exp (-basePosterior V v (z+w) x) /
        partition (basePosterior V v (z+w))) ∂volume) =
    ∫⁻ x in s, ENNReal.ofReal (Real.exp (-shiftedPosterior V v z w x) /
      partition (shiftedPosterior V v z w)) ∂volume
  rw [shiftedPartition_eq,← lintegral_indicator (hm hs),← lintegral_indicator hs,
    ← lintegral_add_right_eq_self _ w]
  apply lintegral_congr
  intro x
  have hset : (x+w) ∈ ((fun y : E => y-w) ⁻¹' s) ↔ x ∈ s := by
    change x+w-w ∈ s ↔ x ∈ s
    rw [add_sub_cancel_right]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem (hset.mpr hx),indicator_of_mem hx]
    unfold basePosterior shiftedPosterior quadratic
    rw [show x+w-(z+w)=x-z by abel]
  · rw [indicator_of_notMem (mt hset.mp hx),indicator_of_notMem hx]

private theorem entropy_toReal (U Q : E → ℝ) (hU : Continuous U) (hQ : Continuous Q)
    (hQU : Integrable (fun x => Real.exp (-(U x+Q x))) (volume : Measure E))
    (hIQ : Integrable (fun x => Real.exp (-Q x)) (volume : Measure E))
    (hUI : Integrable U (gibbs (fun x => U x+Q x))) :
    (klDiv (gibbs (fun x => U x+Q x)) (gibbs Q)).toReal =
      -(∫ x, U x ∂(gibbs (fun x => U x+Q x))) +
        (Real.log (partition Q) - Real.log (partition (fun x => U x+Q x))) := by
  let K := fun x => U x+Q x
  let : IsProbabilityMeasure (gibbs K) := gibbs_probability hQU
  let : IsProbabilityMeasure (gibbs Q) := gibbs_probability hIQ
  have hac : gibbs K ≪ gibbs Q :=
    (tilted_absolutelyContinuous _ _).trans (absolutelyContinuous_tilted hIQ)
  have hEq := gibbsLogRatio_ae K Q (hU.add hQ) hQU hIQ
  have hE : llr (gibbs K) (gibbs Q) =ᵐ[gibbs K]
      fun x => -U x+(Real.log (partition Q)-Real.log (partition K)) := by
    filter_upwards [hEq] with x hx
    rw [hx]
    unfold gibbsLogRatio K
    ring
  have hi := (hUI.neg.add (integrable_const
    (Real.log (partition Q)-Real.log (partition K)))).congr hE.symm
  have hUi : Integrable (fun x => -U x) (gibbs K) := hUI.neg
  rw [toReal_klDiv hac hi,probReal_univ,probReal_univ,add_sub_cancel_right,
    integral_congr_ae hE,integral_add hUi (integrable_const _),integral_neg,
    integral_const,probReal_univ,one_smul]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem shifted_entropy_identity {μ : Measure Ω} [IsProbabilityMeasure μ]
    (U V : E → ℝ) (hU : Continuous U) (hV : Continuous V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) (z w : E) (X Y : Ω → E)
    (hX : Measurable X) (hY : Measurable Y)
    (hL : μ.map X = gibbs (basePosterior U v z))
    (hR : μ.map (fun ω => Y ω-w) = gibbs (shiftedPosterior V v z w))
    (hUI : Integrable (fun ω => U (X ω)) μ)
    (hVI : Integrable (fun ω => V (Y ω)) μ) :
    Real.log (density (gibbs U) v z / density (gibbs V) v (z+w)) =
      (∫ ω, -U (X ω) + V (Y ω) ∂μ) +
      (klDiv (gibbs (shiftedPosterior V v z w)) (gibbs (quadratic v z))).toReal -
      (klDiv (gibbs (basePosterior U v z)) (gibbs (quadratic v z))).toReal +
      (Real.log (partition V)-Real.log (partition U)) := by
  let Q := quadratic v z
  let Vw := fun x => V (x+w)
  have hVw : Continuous Vw := hV.comp (continuous_id.add continuous_const)
  have hiVw : Integrable (fun x => Real.exp (-Vw x)) (volume : Measure E) :=
    hIV.comp_add_right w
  have hYw : Measurable (fun ω => Y ω-w) := hY.sub_const w
  have hEval : (fun ω => Vw (Y ω-w)) = fun ω => V (Y ω) := by
    funext ω
    unfold Vw
    rw [sub_add_cancel]
  have hUI' : Integrable U (gibbs (basePosterior U v z)) := by
    rw [← hL,integrable_map_measure hU.aestronglyMeasurable hX.aemeasurable]
    exact hUI
  have hVI' : Integrable Vw (gibbs (shiftedPosterior V v z w)) := by
    rw [← hR,integrable_map_measure hVw.aestronglyMeasurable hYw.aemeasurable]
    change Integrable (fun ω => Vw (Y ω-w)) μ
    rwa [hEval]
  have iL := integral_map (μ:=μ) hX.aemeasurable (f:=U) hU.aestronglyMeasurable
  rw [hL] at iL
  have iR := integral_map (μ:=μ) hYw.aemeasurable (f:=Vw) hVw.aestronglyMeasurable
  rw [hR] at iR
  change (∫ y, Vw y ∂gibbs (shiftedPosterior V v z w)) = (∫ ω, Vw (Y ω-w) ∂μ) at iR
  rw [hEval] at iR
  have eL := entropy_toReal U Q hU (quadratic_continuous v z)
    (basePosterior_integrable hU hIU hv z) (quadratic_integrable hv z) hUI'
  have eR := entropy_toReal Vw Q hVw (quadratic_continuous v z)
    (basePosterior_integrable hVw hiVw hv z) (quadratic_integrable hv z) hVI'
  change (klDiv (gibbs (basePosterior U v z)) (gibbs Q)).toReal =
    -(∫ x, U x ∂(gibbs (basePosterior U v z))) +
      (Real.log (partition Q)-Real.log (partition (basePosterior U v z))) at eL
  change (klDiv (gibbs (shiftedPosterior V v z w)) (gibbs Q)).toReal =
    -(∫ x, Vw x ∂(gibbs (shiftedPosterior V v z w))) +
      (Real.log (partition Q)-Real.log (partition (shiftedPosterior V v z w))) at eR
  rw [iL] at eL
  rw [iR,shiftedPartition_eq] at eR
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  change _ = _+(klDiv (gibbs (shiftedPosterior V v z w)) (gibbs Q)).toReal -
    (klDiv (gibbs (basePosterior U v z)) (gibbs Q)).toReal+_
  have hnUI : Integrable (fun ω => -U (X ω)) μ := hUI.neg
  rw [Real.log_div ((gaussian_density_contDiff_pos (gibbs U) hv).2 z).ne'
    ((gaussian_density_contDiff_pos (gibbs V) hv).2 (z+w)).ne',
    log_density_gibbs U hU hIU hv z,log_density_gibbs V hV hIV hv (z+w),
    eL,eR,integral_add hnUI hVI,integral_neg]
  ring

end
end ColdStartV13.ShiftedPosteriorEntropy
