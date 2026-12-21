import ColdStartV13.VisitSpareMehlerProjection
import ColdStartV13.VisitSparePhysical
import ColdStartV13.HeatPosteriorLowerOnly
import Mathlib.MeasureTheory.Function.L2Space

/-! Exact variance pullback for the normalized retained momentum mark in
v13 Eq. (gain). The input comparison prior can be any fixed position
conditional law with finite relative KL to the standard Gaussian. -/
namespace ColdStartV13.VisitFullMomentumHeatScore
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitSpareMehlerProjection ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.ExactLMCMixing ColdStartV13.HeatPosteriorLowerOnly
open ColdStartV13.HeatEntropyDrop ColdStartV13.GaussianConvolution
open ColdStartV13.VisitSparePhysical
open scoped ENNReal InnerProduct
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "Γ" => (stdGaussian X)

private theorem gain_data {p : ℝ} (hp : 0<p) :
    0<(precisionGain p) ∧ (precisionGain p)^2<1 ∧ 1-(precisionGain p)^2=(precisionGain p)^2*p⁻¹ := by
  have hd : 0<1+p := by positivity
  have hn : 0<p/(1+p) := div_pos hp hd
  have hs : (precisionGain p)^2=p/(1+p) := Real.sq_sqrt hn.le
  refine ⟨Real.sqrt_pos.mpr hn, ?_, ?_⟩
  · rw [hs]
    exact (div_lt_one₀ hd).mpr (by linarith)
  · rw [hs]
    field_simp [hp.ne',hd.ne']
    ring

theorem retained_standard (b : ℝ) (hb : b^2<1) : retainedLaw Γ b=Γ := by
  let s := Real.sqrt (1-b^2)
  have hs : b^2+s^2=1 := by rw [show s^2=1-b^2 from Real.sq_sqrt (by linarith)]; ring
  have h := congrArg (fun m : Measure (X×X) => m.map Prod.fst) (readReflection_standard b s hs)
  rw [Measure.map_map measurable_fst (by unfold readReflection; fun_prop)] at h
  simpa only [retainedLaw,s,Function.comp_def,readReflection,Measure.map_fst_prod,
    measure_univ,one_smul] using h

private theorem standard_ell_zero {b : ℝ} (hb : b^2<1) (x : X) : ell Γ b x=0 := by
  have heq := retainedLaw_eq_tilted_reference_density Γ hb
  rw [retained_standard b hb] at heq
  nth_rw 1 [← withDensity_one (μ:=Γ)] at heq
  have hC := (ell_contDiff Γ hb).continuous
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (show AEMeasurable (1 : X→ℝ≥0∞) Γ from aemeasurable_const)
    hC.measurable.exp.ennreal_ofReal.aemeasurable).mp heq
  have hac : (volume : Measure X) ≪ Γ := by
    rw [gaussian_eq_gibbs_quadratic,GibbsCurvature.gibbs]
    exact absolutelyContinuous_tilted (quadratic_integrable (E:=X) one_pos)
  have h := (hac.ae_eq hae).mono fun y hy => by
    change (1:ℝ≥0∞)=ENNReal.ofReal (Real.exp (ell Γ b y)) at hy
    rw [← ENNReal.ofReal_one] at hy
    exact (ENNReal.ofReal_eq_ofReal_iff zero_le_one (Real.exp_nonneg _)).mp hy
  have hh := (continuous_const.ae_eq_iff_eq (volume : Measure X)
    (Real.continuous_exp.comp hC)).mp h
  apply Real.exp_injective
  rw [Real.exp_zero]
  exact (congrFun hh x).symm

private theorem retained_scaled_normalizer (μ : Measure X) {b v : ℝ}
    (hb : 0<b) (hv : 0<v) (hσ : 1-b^2=b^2*v) (y : X) :
    HeatEquation.normalizer (scaledPrior μ b) (1-b^2) (b • y) =
      HeatEquation.normalizer μ v y := by
  unfold HeatEquation.normalizer scaledPrior
  rw [integral_map (by fun_prop) (by unfold HeatEquation.weight; fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [HeatEquation.weight,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hb,
    mul_pow,hσ]
  congr 1
  field_simp [hb.ne',hv.ne']

private theorem neg_potential_ratio (μ : Measure X) [IsProbabilityMeasure μ] {b v : ℝ} (hb : 0<b)
    (hv : 0<v) (hσ : 1-b^2=b^2*v) (y : X) :
    HeatEquation.density (scaledPrior μ b) (1-b^2) (b • y) =
      (HeatEquation.prefactor X (1-b^2)/HeatEquation.prefactor X v) *
      Real.exp (-smoothedPotential μ (Real.sqrt v) y) := by
  have h0 : 0<HeatEquation.prefactor X v := by unfold HeatEquation.prefactor; positivity
  rw [HeatEquation.density,retained_scaled_normalizer μ hb hv hσ]
  have he : -smoothedPotential μ (Real.sqrt v) y = Real.log (HeatEquation.density μ v y) := by
    simp only [smoothedPotential,neg_neg,Real.sq_sqrt hv.le]
    unfold HeatEquation.density HeatEquation.prefactor HeatEquation.normalizer HeatEquation.weight
    congr 2
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change Real.exp (-‖y-x‖^2/(2*v)) = Real.exp (-‖x-y‖^2/(2*v))
    rw [norm_sub_rev x y]
  rw [he]
  have hpos : 0 < HeatEquation.density μ v y := by
    exact (HeatEquation.gaussian_density_contDiff_pos μ hv).2 y
  rw [Real.exp_log hpos,HeatEquation.density]
  field_simp

theorem actual_precision_likelihood_pullback (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 0<p) (y : X) :
    ell μ (precisionGain p) ((precisionGain p) • y) =
      smoothedPotential Γ (Real.sqrt p⁻¹) y-smoothedPotential μ (Real.sqrt p⁻¹) y := by
  obtain ⟨hb,hb₁,hσ⟩ := gain_data hp
  have hv : 0<p⁻¹ := inv_pos.mpr hp
  have hs : 0<1-(precisionGain p)^2 := sub_pos.mpr hb₁
  have hC : 0 < HeatEquation.prefactor X (1-(precisionGain p)^2)/HeatEquation.prefactor X p⁻¹ := by
    unfold HeatEquation.prefactor
    positivity
  have h (ξ : Measure X) [IsProbabilityMeasure ξ] :
      ell ξ (precisionGain p) ((precisionGain p) • y) =
        Real.log (HeatEquation.prefactor X (1-(precisionGain p)^2)/HeatEquation.prefactor X p⁻¹)
          - smoothedPotential ξ (Real.sqrt p⁻¹) y - Real.log (HeatEquation.prefactor X 1)
          + ‖(precisionGain p) • y‖^2/2 := by
    unfold ell
    rw [neg_potential_ratio ξ hb hv hσ,Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  have hΓ := h Γ
  rw [standard_ell_zero hb₁] at hΓ
  linarith only [h μ,hΓ]

theorem actual_precision_law_pullback (μ : Measure X) {p : ℝ} (hp : 0<p) :
    retainedLaw μ (precisionGain p) =
      (observedLaw μ (Real.sqrt p⁻¹)).map (fun y => (precisionGain p) • y) := by
  obtain ⟨hb,_,hσ⟩ := gain_data hp
  have hr : Real.sqrt (1-(precisionGain p)^2)=(precisionGain p)*Real.sqrt p⁻¹ := by
    rw [hσ, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hb.le]
  rw [observedLaw_eq_map,Measure.map_map (by fun_prop) (by fun_prop)]
  unfold retainedLaw
  congr 1
  funext z
  simp only [Function.comp_apply,smul_add,smul_smul,hr]

def normalizedMomentumScore (μ : Measure X) (p : ℝ) (y : X) : X →L[ℝ] ℝ :=
  (precisionGain p)⁻¹ • fderiv ℝ (ell μ (precisionGain p)) y

theorem actual_precision_score_pullback (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 0<p) (y : X) :
    normalizedMomentumScore μ p ((precisionGain p) • y) =
      ((precisionGain p)^2)⁻¹ • (fderiv ℝ (smoothedPotential Γ (Real.sqrt p⁻¹)) y -
        fderiv ℝ (smoothedPotential μ (Real.sqrt p⁻¹)) y) := by
  obtain ⟨hb,hb₁,_⟩ := gain_data hp
  let r := Real.sqrt p⁻¹
  have hr : 0<r := Real.sqrt_pos.mpr (inv_pos.mpr hp)
  have hEq := funext (actual_precision_likelihood_pullback μ hp)
  have hD := (((ell_contDiff μ hb₁).differentiable (by norm_num) ((precisionGain p) • y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_smul (precisionGain p))).fderiv
  change fderiv ℝ (fun z => ell μ (precisionGain p) ((precisionGain p) • z)) y = _ at hD
  rw [hEq] at hD
  change fderiv ℝ (smoothedPotential Γ r-smoothedPotential μ r) y = _ at hD
  rw [fderiv_sub ((smoothedPotential_contDiff Γ hr).differentiable (by norm_num) y)
    ((smoothedPotential_contDiff μ hr).differentiable (by norm_num) y)] at hD
  ext u
  have hU := congrArg (fun L : X →L[ℝ] ℝ => L u) hD
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul] at hU
  unfold normalizedMomentumScore
  simp only [smul_apply,smul_eq_mul]
  rw [hU]
  field_simp [hb.ne']

theorem actual_precision_score_energy (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 0<p) (hK : klDiv μ Γ ≠ ∞) :
    MemLp (normalizedMomentumScore μ p) 2 (retainedLaw μ (precisionGain p)) ∧
      (∫ y, ‖normalizedMomentumScore μ p y‖^2 ∂(retainedLaw μ (precisionGain p))) ≤
        2*(p+1)*(klDiv μ Γ).toReal := by
  let b := precisionGain p
  let v := p⁻¹
  let r := Real.sqrt v
  let S := observedFisher μ Γ r
  let m := retainedLaw μ b
  let C : ℝ := ((b^2)⁻¹)^2
  have hv : 0<v := inv_pos.mpr hp
  have hr : 0<r := Real.sqrt_pos.mpr hv
  obtain ⟨hb,hb₁,_⟩ := gain_data hp
  have hC : 0≤C := sq_nonneg _
  have hQ : Γ = GibbsCurvature.gibbs (quadratic (E:=X) 1) := gaussian_eq_gibbs_quadratic
  have hk := ct_heat_lowerOnly μ (W:=quadratic (E:=X) 1) (h:=1) (v:=v)
    (by unfold quadratic; fun_prop) (quadratic_integrable (E:=X) one_pos) zero_le_one
    (quadratic_strongConvex 1) hv (hQ ▸ hK)
  rw [← hQ] at hk
  have hf : Continuous (normalizedMomentumScore μ p) := by
    unfold normalizedMomentumScore
    exact (continuous_const (y:=(precisionGain p)⁻¹)).smul (((ell_contDiff μ hb₁).fderiv_right (m:=1) (by norm_num)).continuous)
  have hm : Continuous (fun y : X =>
    fderiv ℝ (smoothedPotential Γ r) y-fderiv ℝ (smoothedPotential μ r) y) :=
    ((smoothedPotential_contDiff Γ hr).fderiv_right (m:=1) (by norm_num)).continuous.sub
      ((smoothedPotential_contDiff μ hr).fderiv_right (m:=1) (by norm_num)).continuous
  have hm' : Measurable (fun y : X => ENNReal.ofReal
    (‖fderiv ℝ (smoothedPotential Γ r) y-fderiv ℝ (smoothedPotential μ r) y‖^2)) :=
    (hm.norm.pow 2).measurable.ennreal_ofReal
  have hf' : Measurable (fun y : X => ENNReal.ofReal (‖normalizedMomentumScore μ p y‖^2)) :=
    (hf.norm.pow 2).measurable.ennreal_ofReal
  have hE : (∫⁻ y, ENNReal.ofReal (‖normalizedMomentumScore μ p y‖^2) ∂m) =
      ENNReal.ofReal C*S := by
    rw [show m= (observedLaw μ r).map (fun y => b • y) from actual_precision_law_pullback μ hp,
      lintegral_map hf' (by fun_prop)]
    change _ = ENNReal.ofReal C * (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (smoothedPotential Γ r) y - fderiv ℝ (smoothedPotential μ r) y‖^2) ∂(observedLaw μ r))
    rw [← lintegral_const_mul _ hm']
    refine lintegral_congr (fun y => ?_)
    rw [show normalizedMomentumScore μ p (b • y) =
      (b^2)⁻¹ • (fderiv ℝ (smoothedPotential Γ r) y-fderiv ℝ (smoothedPotential μ r) y)
      from actual_precision_score_pullback μ hp y,
      norm_smul, Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,
      ENNReal.ofReal_mul hC]
  have hi : Integrable (fun y => ‖normalizedMomentumScore μ p y‖^2) m := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hf.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp
    change (∫⁻ y, ENNReal.ofReal (‖normalizedMomentumScore μ p y‖^2) ∂m) ≠ ∞
    rw [hE]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.1
  refine ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hi,?_⟩
  have hR := congrArg ENNReal.toReal hE
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hf.norm.pow 2).aestronglyMeasurable] at hR
  rw [hR]
  have hh : (1+v)*v/2*S.toReal ≤ (klDiv μ Γ).toReal := by
    have ht := hk.2
    simp only [one_mul] at ht
    exact ht.trans (sub_le_self _ ENNReal.toReal_nonneg)
  have hd : 0<1+p := by positivity
  have hb2 : b^2=p/(1+p) := Real.sq_sqrt (by positivity)
  have hM : C = (2*(p+1))*((1+v)*v/2) := by
    dsimp only [C,v]
    rw [hb2]
    field_simp [hp.ne',hd.ne']
    ring
  rw [hM,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

/-- The manuscript's simpler O(p) envelope on the actual gain range. -/
theorem actual_precision_score_bound (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 10≤p) (hK : klDiv μ Γ ≠ ∞) :
    (∫ y, ‖normalizedMomentumScore μ p y‖^2 ∂(retainedLaw μ (precisionGain p))) ≤
      3*p*(klDiv μ Γ).toReal := by
  refine (actual_precision_score_energy μ (by linarith) hK).2.trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg

end
end ColdStartV13.VisitFullMomentumHeatScore

open ColdStartV13.VisitFullMomentumHeatScore
