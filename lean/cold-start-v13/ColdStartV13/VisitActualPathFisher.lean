import ColdStartV13.VisitFullMomentumHeatScore
import ColdStartV13.VisitRetainedKernelLaw
import ColdStartV13.Reuse.TauCeti.ConditionalKL
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace ColdStartV13.VisitActualPathFisher
open MeasureTheory ProbabilityTheory InformationTheory Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitRetainedKernelLaw ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitFullMomentumHeatScore ColdStartV13.VisitSparePhysical
open ColdStartV13.TauCetiPort
open scoped ENNReal
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "Γ" => (stdGaussian X)

def precisionClock (p : ℝ) : ℝ := -Real.log (precisionGain p)

theorem exact_precision_observation {p : ℝ} (hp : 0<p) (z : X×X) :
    observedPair (precisionClock p) z =
      precisionGain p • z.1+√(1-(precisionGain p)^2) • z.2 := by
  let g := precisionGain p
  have hg : 0<g := Real.sqrt_pos.2 (by positivity)
  have hg2 : g^2=p/(1+p) := Real.sq_sqrt (by positivity)
  have hg₁ : g^2≤1 := by
    rw [hg2,div_le_iff₀ (by positivity)]
    linarith
  have hE : Real.exp (-precisionClock p) = g := by
    simp [precisionClock,show precisionGain p=g by rfl,Real.exp_log hg]
  have hR : Real.exp (2*precisionClock p) = (g^2)⁻¹ := by
    rw [show 2*precisionClock p = -((-precisionClock p)+(-precisionClock p)) by ring,
      Real.exp_neg,Real.exp_add,hE,pow_two]
  unfold observedPair OUIntegratedMark.clock
  rw [hE,hR,smul_add,smul_smul]
  congr 1
  have hR₀ : 0≤ (g^2)⁻¹-1 := by
    apply sub_nonneg.mpr
    have hle := one_div_le_one_div_of_le (show 0<g^2 by positivity) hg₁
    simpa only [one_div, inv_one] using hle
  have he : g*√((g^2)⁻¹-1) = √(1-g^2) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hR₀,Real.sq_sqrt (sub_nonneg.mpr hg₁)]
    field_simp [hg.ne']
  rw [he]

/-- The marked squared price on the actual retained momentum joint law,
with the position marginal unchanged, is controlled by the incoming
conditional entropy rather than any uniform bound over fibres. The
jointly measurable representative need only agree fibrewise a.e. -/
theorem actual_conditional_curvature_price
    (ν η : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (κ : Kernel X X) [IsMarkovKernel κ]
    {p a : ℝ} (hp : 10≤p) (ha : 0≤a)
    (k : X×X → ℝ) (hk : Measurable k) (hk₀ : ∀ z, 0≤k z)
    (hK : klDiv (ν ⊗ₘ κ) (η.prod Γ) ≠ ∞)
    (hpoint : ∀ᵐ x ∂ν, ∀ᵐ y ∂lowerMomentumKernel κ (precisionClock p) x,
        k (x,y) ≤ a*‖normalizedMomentumScore (κ x) p y‖^2) :
    let μ := retainedLower (ν ⊗ₘ κ) (precisionClock p)
    Integrable k μ ∧
      (∫ z, k z ∂μ) ≤ (3*a)*p *
        ((klDiv (ν ⊗ₘ κ) (η.prod Γ)).toReal - (klDiv ν η).toReal) := by
  intro μ
  let κ' := lowerMomentumKernel κ (precisionClock p)
  let b := ENNReal.ofReal ((3*a)*p)
  let K := ∫⁻ x, klDiv (κ x) Γ ∂ν
  have hM (x : X) : κ' x = retainedLaw (κ x) (precisionGain p) := by
    rw [show κ'=lowerMomentumKernel κ (precisionClock p) by rfl,lowerMomentumKernel_apply]
    unfold retainedLaw
    congr 1
    exact funext (exact_precision_observation (by linarith))
  let _ : IsMarkovKernel κ' := by
    unfold κ' lowerMomentumKernel
    exact Kernel.IsMarkovKernel.map _ (by unfold observedPair; fun_prop)
  have hμ : μ = ν ⊗ₘ κ' := retained_lower_measure_disintegration ν κ _
  have hchain : klDiv (ν ⊗ₘ κ) (η.prod Γ) = klDiv ν η + K := by
    rw [← Measure.compProd_const]
    exact klDiv_compProd_eq_add_lintegral
  have hfinite : klDiv ν η ≠ ∞ ∧ K ≠ ∞ := by
    rw [hchain, ENNReal.add_ne_top] at hK
    exact hK
  have hmeas : Measurable (fun x => klDiv (κ x) Γ) := by
    simpa only [Kernel.const_apply] using (Kernel.measurable_klDiv κ (Kernel.const X Γ))
  have hB : 0≤(3*a)*p := mul_nonneg (mul_nonneg (by norm_num) ha) (by linarith)
  have hE : (∫⁻ z, ENNReal.ofReal (k z) ∂μ) ≤ b*K := by
    rw [hμ, Measure.lintegral_compProd hk.ennreal_ofReal, ← lintegral_const_mul b hmeas]
    refine lintegral_mono_ae ?_
    filter_upwards [hpoint,ae_lt_top hmeas hfinite.2] with x hx hxK
    rw [hM] at hx ⊢
    have hL := (actual_precision_score_energy (κ x) (p:=p) (by linarith) hxK.ne).1
    have hP := actual_precision_score_bound (κ x) hp hxK.ne
    have hA := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
    have ht : (∫⁻ y, ENNReal.ofReal (a*‖normalizedMomentumScore (κ x) p y‖^2)
        ∂retainedLaw (κ x) (precisionGain p)) =
      ENNReal.ofReal (a*(∫ y, ‖normalizedMomentumScore (κ x) p y‖^2
        ∂retainedLaw (κ x) (precisionGain p))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hA.const_mul a)]
      · rw [integral_const_mul]
      · exact ae_of_all _ fun _ => mul_nonneg ha (sq_nonneg _)
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (a*‖normalizedMomentumScore (κ x) p y‖^2)
          ∂retainedLaw (κ x) (precisionGain p) :=
        lintegral_mono_ae (hx.mono (fun _ h => ENNReal.ofReal_le_ofReal h))
      _ ≤ _ := by
        rw [ht,show b = ENNReal.ofReal ((3*a)*p) by rfl,
          ← ENNReal.ofReal_toReal hxK.ne, ← ENNReal.ofReal_mul hB]
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_left hP ha).trans_eq (by ring)
  have hF := (hE.trans_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.2).lt_top).ne
  have hi : Integrable k μ :=
    (lintegral_ofReal_ne_top_iff_integrable hk.aestronglyMeasurable (ae_of_all _ hk₀)).mp hF
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hk₀) hk.aestronglyMeasurable]
  have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.2) hE
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB] at hbound
  rw [hchain,ENNReal.toReal_add hfinite.1 hfinite.2,add_sub_cancel_left]
  exact hbound

#print axioms actual_conditional_curvature_price
end
end ColdStartV13.VisitActualPathFisher
