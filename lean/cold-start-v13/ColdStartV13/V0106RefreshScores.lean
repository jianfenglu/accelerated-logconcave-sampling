import ColdStartV13.V0106RefreshScoresCore
import ColdStartV13.V0106SuccessorPair
import ColdStartV13.VisitTerminalRefreshPhysicalNoise

/-! Comparison before and after the terminal OU momentum refresh,
with the same position heat, the same observed joint law, and the
original (unfloored) transported precision. -/
namespace ColdStartV13.V0106RefreshScores
open MeasureTheory ProbabilityTheory Set Filter Real InnerProductSpace
open VisitArrayConditioning VisitObservedPhaseWhite ComparisonMomentStep
open VisitTerminalRefreshPrecision VisitSparePhysical V0808RetainedFisherRealization
open SourcePhaseRetained VisitActualPositionFisher TwoNoiseScoreProjection TwoNoiseScoreLaws
open VisitActualPhaseMomentumL2 RetainedWarmLikelihood VisitEdropInitialConditionalMarks
open VisitFullMomentumHeatScore
open private std_open from ColdStartV13.VisitActualPhaseMomentumL2
open scoped ENNReal Gradient RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

private theorem cond_congr (P Q : Measure S) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (he : P=Q) (x : X) : P.condKernel x=Q.condKernel x := by subst Q; rfl

private theorem gain_mem {p : ℝ} (hp : 0<p) : precisionGain p∈Ioo 0 1 := by
  have hd : 0<1+p := by linarith
  have h : 0<p/(1+p) := div_pos hp hd
  refine ⟨sqrt_pos.mpr h,?_⟩
  have h' : (precisionGain p)^2<1 := (sq_sqrt h.le).trans_lt ((div_lt_one hd).2 (by linarith))
  by_contra! hn
  nlinarith only [hn,h',sq_nonneg (precisionGain p-1)]

/-- Original retained momentum is exactly the positive-time physical
refresh on the original joint prior, not an independent copy. -/
theorem original_eq (P : Measure S) [IsProbabilityMeasure P] {ξ : ℝ} (hξ : 0≤ξ) :
    original P ξ=observed P (exp (-(log (1+ξ)/2))) := by
  obtain ⟨ha,hσ⟩ := VisitTerminalRefreshPhysicalNoise.clock_coefficients hξ
  unfold original retainedPrior observed momentumObservedLaw
  rw [Measure.map_map measurable_swap (retainMomentum_lipschitz (E:=X) ξ).choose_spec.continuous.measurable]
  congr 1
  funext z
  apply Prod.ext
  · rfl
  · change (√(1+ξ))⁻¹ • (z.1.2+√ξ • z.2)=
      exp (-(log (1+ξ)/2)) • z.1.2+√(1-(exp (-(log (1+ξ)/2)))^2) • z.2
    rw [hσ,ha,smul_add,smul_smul]

theorem original_zero (P : Measure S) [IsProbabilityMeasure P] : original P 0=P := by
  rw [original_eq P le_rfl]
  unfold observed momentumObservedLaw
  simp only [add_zero,log_one,zero_div,neg_zero,exp_zero,one_pow,sub_self,sqrt_zero]
  rw [show observeMomentum (E:=X) 1 0=Prod.fst from funext (fun z=>by
    simp [observeMomentum]),Measure.map_fst_prod,measure_univ,one_smul]

/-- Retained law before the final position heat, with momentum as first
coordinate, on the same actual observation for both precisions. -/
theorem retained_eq_swap (P : Measure S) [IsProbabilityMeasure P] (ξ : ℝ)
    {p : ℝ} (hp : 0<p) :
    retained P ξ p=(observed (original P ξ) (precisionGain p)).map Prod.swap := by
  unfold retained observed momentumObservedLaw
  have hm : Measurable (observeMomentum (E:=X) (precisionGain p) (√(1-(precisionGain p)^2))) := by
    unfold observeMomentum; fun_prop
  rw [Measure.map_map measurable_swap hm]
  congr 1
  funext z
  apply Prod.ext
  · change (sqrt (1+p⁻¹))⁻¹ • (z.1.2+sqrt p⁻¹ • z.2)=_
    rw [smul_add,smul_smul,(exact_precision_coefficients hp).2,(exact_precision_coefficients hp).1]; rfl
  · rfl

theorem observed_compose (P : Measure S) [IsProbabilityMeasure P] {t p : ℝ} (ht : 0≤t) (hp : 0<p) :
    observed (observed P (exp (-t))) (precisionGain p)=observed P (precisionGain (refresh t p)) := by
  have hβ := gain_mem hp
  have ha : exp (-t)∈Icc 0 1 := ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩
  have e : precisionGain (refresh t p)=precisionGain p*exp (-t) := (gain_refresh ht hp).trans (mul_comm _ _)
  rw [e]
  exact VisitTerminalRefreshObservation.compose P _ _ ha ⟨hβ.1.le,hβ.2⟩

theorem position_refresh (P : Measure S) [IsProbabilityMeasure P] {ξ p : ℝ} (hξ : 0≤ξ) (hp : 0<p)
    (b : ℝ) (V : X→ℝ) :
    let t := log (1+ξ)/2
    V0808RetainedFisherRealization.mark P b ξ p V=V0808RetainedFisherRealization.mark P b 0 (refresh t p) V := by
  intro t
  have ht : 0≤t := div_nonneg (log_nonneg (by linarith)) (by norm_num)
  have he : retained P ξ p=retained P 0 (refresh t p) := by
    rw [retained_eq_swap P _ hp,retained_eq_swap P _ (refresh_pos ht hp),original_eq P hξ,
      original_zero,observed_compose P ht hp]
  funext z
  unfold V0808RetainedFisherRealization.mark
  rw [cond_congr _ _ he]

/-- Equality of the normalized conditional laws implies exact equality
of their smooth log likelihoods everywhere in the fibre.  A RN
derivative is not differentiated: smooth positive versions are first
identified pointwise using full support. -/
theorem ell_eq_of_read {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c b : ℝ} (hc : c^2<1) (hb : b^2<1) (eq : retainedLaw P c=retainedLaw Q b) :
    ell P c=ell Q b := by
  have hP := (ell_contDiff P hc).continuous
  have hQ := (ell_contDiff Q hb).continuous
  rw [retainedLaw_eq_tilted_reference_density P hc, retainedLaw_eq_tilted_reference_density Q hb] at eq
  have e := (withDensity_eq_iff_of_sigmaFinite
    hP.measurable.exp.ennreal_ofReal.aemeasurable hQ.measurable.exp.ennreal_ofReal.aemeasurable).mp eq
  let : (stdGaussian X).IsOpenPosMeasure := std_open
  apply (hP.ae_eq_iff_eq (stdGaussian X) hQ).mp
  filter_upwards [e] with x hx
  apply exp_injective
  exact (ENNReal.ofReal_eq_ofReal_iff (exp_nonneg _) (exp_nonneg _)).mp hx

private theorem fibre_of_observed (P : Measure S) [IsProbabilityMeasure P] {c : ℝ}
    (hc : c∈Ioo 0 1) :
    ∀ᵐ x ∂(observed P c).fst, retainedLaw (P.condKernel x) c=(observed P c).condKernel x := by
  let M := observed P c
  have hJ : M=P.fst⊗ₘfibre P.condKernel c := actual_observed_cond P hc.1 hc.2.le
  have hf : M.fst=P.fst := by rw [hJ,Measure.fst_compProd]
  have hM : M=M.fst⊗ₘfibre P.condKernel c := by rw [hf]; exact hJ
  have h := eq_condKernel_of_measure_eq_compProd _ hM
  filter_upwards [h] with x hx
  exact (fibre_eq P.condKernel hc.1 hc.2.le x).symm.trans hx

/-- The observed joint-law identity determines the factor between the
two genuine normalized conditional momentum scores on that law. -/
theorem momentum_of_observed {P Q : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p p' a : ℝ} (hp : 0<p) (hp' : 0<p') (ha : 0<a)
    (hGain : precisionGain p'=a*precisionGain p)
    (eq : observed P (precisionGain p)=observed Q (precisionGain p')) :
    sourceZ P p =ᵐ[observed P (precisionGain p)] fun z=>a • sourceZ Q p' z := by
  let M := observed P (precisionGain p)
  let N := observed Q (precisionGain p')
  have hc := gain_mem hp
  have hb := gain_mem hp'
  have hP := fibre_of_observed P hc
  have hQ := fibre_of_observed Q hb
  have hν : ∀ᵐ x ∂M.fst, retainedLaw (P.condKernel x) (precisionGain p)=retainedLaw (Q.condKernel x) (precisionGain p') := by
    change ∀ᵐ x ∂N.fst, retainedLaw (Q.condKernel x) (precisionGain p')=N.condKernel x at hQ
    have e : M=N := eq
    have hf : N.fst=M.fst := congrArg Measure.fst e.symm
    rw [hf] at hQ
    filter_upwards [hP,hQ] with x h1 h2
    exact h1.trans ((cond_congr M N e x).trans h2.symm)
  have h := ae_of_ae_map measurable_fst.aemeasurable hν
  filter_upwards [h] with z hz
  have hsq {a : ℝ} (ha : a∈Ioo 0 1) : a^2<1 := by
    nlinarith only [mul_pos (sub_pos.mpr ha.2) (show 0<1+a by linarith [ha.1])]
  have he := ell_eq_of_read (hsq hc) (hsq hb) hz
  unfold sourceZ normalizedMomentumScore
  rw [he,map_smul,map_smul,smul_smul,hGain]
  congr 1
  field_simp [ha.ne',hc.1.ne']

theorem physical_refresh (P : Measure S) [IsProbabilityMeasure P] (b : ℝ)
    {ξ p : ℝ} (hξ : 0≤ξ) (hp : 0<p) (V : X→ℝ) :
    physical P b ξ p V=pairing (fun r=>physical P b 0 r V) (log (1+ξ)/2) p := by
  let t := log (1+ξ)/2
  have ht : 0≤t := div_nonneg (log_nonneg (by linarith)) (by norm_num)
  let Λ := noisyPhase P b ξ
  let B := noisyPhase P b 0
  let : IsProbabilityMeasure Λ := noisyPhase_probability P b ξ
  let : IsProbabilityMeasure B := noisyPhase_probability P b 0
  have ec : observed B (exp (-t))=Λ := VisitTerminalRefreshPhysicalNoise.actual P b hξ
  have eq : observed Λ (precisionGain p)=observed B (precisionGain (refresh t p)) := by
    rw [←ec,observed_compose B ht hp]
  have hZ := momentum_of_observed hp (refresh_pos ht hp) (exp_pos (-t)) (gain_refresh ht hp) eq
  have hU := position_refresh P hξ hp b V
  let f := fun z:S=>⟪V0808RetainedFisherRealization.mark P b 0 (refresh t p) V z,sourceZ B (refresh t p) z⟫
  change (∫z,⟪V0808RetainedFisherRealization.mark P b ξ p V z,sourceZ Λ p z⟫ ∂observed Λ (precisionGain p))=
    exp (-t)*(∫z,f z ∂observed B (precisionGain (refresh t p)))
  rw [←eq,←integral_const_mul,hU]
  apply integral_congr_ae
  filter_upwards [hZ] with z hz
  rw [hz,real_inner_smul_right]

end
end ColdStartV13.V0106RefreshScores
#assert_standard_axioms ColdStartV13.V0106RefreshScores.physical_refresh
