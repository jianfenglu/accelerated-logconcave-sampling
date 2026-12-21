import ColdStartV13.VisitActualSpareHistoryInterval
import ColdStartV13.VisitFullMomentumHeatScore

/-! The endpoint cap is a genuine score-energy estimate on the
actual high precision tail, integrated under the same retained Bayes law. -/
namespace ColdStartV13.VisitSpareEndpointScore
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitFullMomentumHeatScore ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSourceSpareScoreProjection ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitActualSpareHistoryInterval
open scoped ENNReal
noncomputable section
variable {I A : Type*} [Fintype I] [MeasurableSpace A]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

def spareRelativeScoreCLM (ν : Measure X) (c p : ℝ) (y : X) : X→L[ℝ]ℝ :=
  (√(spareVariance c p))⁻¹ • fderiv ℝ (RetainedWarmLikelihood.ell ν (absoluteGain c p)) y

theorem spare_CLM_apply (ν : Measure X) (c p : ℝ) (y u : X) :
    spareRelativeScoreCLM ν c p y u = spareCovector ν c p y u := by
  simp only [spareRelativeScoreCLM,spareCovector,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem spare_CLM_energy (ν : Measure X) [IsProbabilityMeasure ν] {c p : ℝ}
    (hc0 : 0≤c) (hc1 : c≤1/128) (hp : 10≤p) (hK : klDiv ν γ ≠ ∞) :
    MemLp (spareRelativeScoreCLM ν c p) 2 (physicalMomentumLaw ν c p) ∧
    (∫ y, ‖spareRelativeScoreCLM ν c p y‖^2 ∂(physicalMomentumLaw ν c p)) ≤
      5*p*(klDiv ν γ).toReal := by
  let b := absoluteGain c p
  let q := b^2/(1-b^2)
  let R := √(1-c)
  have hp0 : 0<p := by linarith
  have hR : 0<R := Real.sqrt_pos.mpr (by linarith)
  have hR2 : R^2=1-c := Real.sq_sqrt (by linarith)
  have hN : 1/(2*p) ≤ 1-b^2 := physical_noise_lower hc0 hc1 hp
  have hb : 0<b := physical_gain_positive hc0 hc1 hp
  have hb₁ : 0<1-b^2 := (by positivity : 0 < (1:ℝ)/(2*p)).trans_le hN
  have hq : 0<q := div_pos (sq_pos_of_pos hb) hb₁
  have hbq : precisionGain q=b := by
    unfold precisionGain
    rw [show q/(1+q)=b^2 by dsimp [q]; field_simp [hb₁.ne']; ring,Real.sqrt_sq hb.le]
  have hr : √(spareVariance c p)=R*b := by
    change √(spareVariance c p)=R*(√(spareVariance c p)/R)
    field_simp [hR.ne']
  have hEq : spareRelativeScoreCLM ν c p = R⁻¹ • normalizedMomentumScore ν q := by
    funext y
    change _ = R⁻¹ • normalizedMomentumScore ν q y
    unfold spareRelativeScoreCLM normalizedMomentumScore
    rw [hbq,hr,smul_smul,mul_inv, mul_comm R⁻¹]
  have hLaw : physicalMomentumLaw ν c p = RetainedWarmLikelihood.retainedLaw ν (precisionGain q) := by
    rw [hbq]
    exact physical_law_is_absolute_observation ν c p
  rw [hEq,hLaw]
  obtain ⟨hLp,hEv⟩ := actual_precision_score_energy ν hq hK
  refine ⟨hLp.const_smul _,?_⟩
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),mul_pow,
    integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hEv (sq_nonneg _)).trans ?_
  have hqE : q+1 ≤ 2*p := by
    have he : q+1=(1-b^2)⁻¹ := by dsimp [q]; field_simp [hb₁.ne']; ring
    rw [he,← one_div,(div_le_iff₀ hb₁)]
    exact (div_le_iff₀ (show 0<2*p by positivity)).mp hN |>.trans_eq (mul_comm _ _)
  have hCoeff : (R⁻¹)^2*(2*(q+1)) ≤ 5*p := by
    rw [inv_pow,hR2,inv_mul_eq_div]
    apply (div_le_iff₀ (by linarith : 0<1-c)).mpr
    nlinarith only [hqE,mul_le_mul_of_nonneg_right hc1 hp0.le,hp0]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hCoeff ENNReal.toReal_nonneg

theorem spare_history_mark_endpoint (K : Kernel A X) [IsMarkovKernel K]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (Orig : ℝ≥0∞) (hOrig : Orig≠∞)
    (hEntropy : (∫⁻ A₀,klDiv (K A₀) γ ∂ρ)≤Orig)
    {c p B : ℝ} (hc0 : 0≤c) (hc1 : c≤1/128) (hp : 10≤p) (hB : 0≤B)
    {M : Type*} [Fintype M] (u : M→A→X)
    (hFrame : ∀ A₀ (F : X→L[ℝ]ℝ), (∑ i, ‖F (u i A₀)‖^2) ≤ B*‖F‖^2) :
    (∫⁻ A₀,∑ i, directionalMarkPrice K c (u i) p A₀ ∂ρ) ≤ ENNReal.ofReal (5*B*p)*Orig := by
  have hP : 0<p := by linarith
  have hC : 0≤5*B*p := by positivity
  have hM : Measurable (fun A₀ => klDiv (K A₀) γ) := by
    simpa only [Kernel.const_apply] using
      (Kernel.measurable_klDiv K (Kernel.const A γ))
  have hF := ae_lt_top hM (hEntropy.trans_lt hOrig.lt_top).ne
  refine le_trans ?_ (mul_le_mul_right hEntropy _)
  rw [←lintegral_const_mul _ hM]
  apply lintegral_mono_ae
  filter_upwards [hF] with A₀ hA
  let ν := K A₀
  let P := physicalMomentumLaw ν c p
  let F := spareRelativeScoreCLM ν c p
  obtain ⟨hLp,hEv⟩ := spare_CLM_energy ν hc0 hc1 hp hA.ne
  have hFm : Measurable F := by
    have hβ : (absoluteGain c p)^2<1 :=
      sub_pos.mp ((by positivity : 0<(1:ℝ)/(2*p)).trans_le (physical_noise_lower hc0 hc1 hp))
    unfold F spareRelativeScoreCLM
    have hCont := ((RetainedWarmLikelihood.ell_contDiff ν hβ).fderiv_right (m:=1) (by norm_num)).continuous
    exact (hCont.const_smul ((√(spareVariance c p))⁻¹ : ℝ)).measurable
  have hi : Integrable (fun y => ‖F y‖^2) P :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  simp only [directionalMarkPrice,max_eq_right hp]
  simp_rw [←spare_CLM_apply]
  change (∑ i, ∫⁻ y, ENNReal.ofReal (‖F y (u i A₀)‖^2) ∂P) ≤ _
  have hG (i : M) : Measurable (fun y => ENNReal.ofReal (‖F y (u i A₀)‖^2)) := by
    have hE := (ContinuousLinearMap.apply ℝ ℝ (u i A₀)).continuous.measurable
    exact ((hE.comp hFm).norm.pow_const 2).ennreal_ofReal
  rw [←lintegral_finsetSum _ (fun i _ => hG i)]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (B*‖F y‖^2) ∂P := by
      apply lintegral_mono
      intro y
      change (∑ i, ENNReal.ofReal (‖F y (u i A₀)‖^2)) ≤ ENNReal.ofReal (B*‖F y‖^2)
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖F y (u i A₀)‖)]
      exact ENNReal.ofReal_le_ofReal (hFrame A₀ (F y))
    _ ≤ _ := by
      rw [←ofReal_integral_eq_lintegral_ofReal (hi.const_mul B) (ae_of_all _ fun y => by positivity),
        integral_const_mul,←ENNReal.ofReal_toReal hA.ne,←ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      convert mul_le_mul_of_nonneg_left hEv hB using 1
      ring

end
end ColdStartV13.VisitSpareEndpointScore
open ColdStartV13.VisitSpareEndpointScore
