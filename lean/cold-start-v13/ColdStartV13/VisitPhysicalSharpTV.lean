import ColdStartV13.ModeratePhysicalReadout

/-!
# Exact physical-step TV without a dimension factor

The source's RMS implementation estimate contains √d. The selected
small-growth inequality pays for that term as well as the refresh
condition number, so the stated physical TV estimate contains neither.
-/
namespace ColdStartV13.VisitPhysicalSharpTV

open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.ModeratePhysicalTV ColdStartV13.ModerateFinalBudget ColdStartV13.TVTransfer
open scoped NNReal ENNReal ProbabilityTheory

noncomputable section

theorem pay_noise_and_dimension {e ξ N R d M : ℝ}
    (he : 0 < e) (he₁ : e ≤ 1) (hξ : 0 < ξ)
    (hD : √d ≤ R) (hN : ξ⁻¹ ≤ N)
    (hg : N+R ≤ e^(-(1/16:ℝ))) (hM : 1 ≤ M) :
    e*√(1+ξ⁻¹)*(M+√d) ≤ 4*M := by
  let J := 1+N+R
  let w := √e
  have hw : 0 < w := Real.sqrt_pos.2 he
  have hw₁ : w ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt he₁
  have hN0 : 0 ≤ N := (inv_nonneg.mpr hξ.le).trans hN
  have hR0 : 0 ≤ R := (Real.sqrt_nonneg _).trans hD
  have hJ : 1 ≤ J := by unfold J; linarith
  have hJ0 : 0 ≤ J := by linarith
  have hm0 : 0 ≤ M := by linarith
  have hJS : J ≤ 2*w⁻¹ := by
    have hh := small_growth_inverse_sqrt he he₁ hg
    have hInv : 1 ≤ w⁻¹ := (one_le_inv₀ hw).2 hw₁
    unfold J
    change N+R ≤ w⁻¹ at hh
    linarith only [hh,hInv]
  have hMul : e*J^2 ≤ 4 := by
    calc
      _ ≤ e*(2*w⁻¹)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ0 hJS 2) he.le
      _ = _ := by
        rw [← show w^2=e from Real.sq_sqrt he.le]
        field_simp [hw.ne']
        norm_num
  have hC : √(1+ξ⁻¹) ≤ J := by
    have h1 : 1+ξ⁻¹ ≤ J := by unfold J; linarith only [hN,hR0]
    have h2 : J ≤ J^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hJ) hJ0]
    have hh := Real.sqrt_le_sqrt (h1.trans h2)
    rwa [Real.sqrt_sq hJ0] at hh
  have hMm : M+√d ≤ M*J := by
    have h₁ := mul_le_mul_of_nonneg_right hM hR0
    unfold J
    nlinarith only [hD,h₁,mul_nonneg hm0 hN0]
  calc
    _ ≤ e*J*(M*J) := mul_le_mul (mul_le_mul_of_nonneg_left hC he.le) hMm
      (by positivity) (by positivity)
    _ = (e*J^2)*M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hMul hm0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X]

/-- Source lemma implementation, first assertion, conditional exactly
on the source weighted-maximum RMS mismatch of the two impulses. -/
theorem physical_local_tv_sharp (μ : Measure X) [IsProbabilityMeasure μ]
    (a b : X → E) (ha : Measurable a) (hb : Measurable b) {e ξ N R gain M : ℝ}
    (he : 0 < e) (he₁ : e ≤ 1) (hξ : 0 < ξ)
    (hR : √(Module.finrank ℝ E:ℝ) ≤ R)
    (hN : ξ⁻¹ ≤ N) (hsmall : N+R ≤ e^(-(1/16:ℝ))) (hg : 0 ≤ gain) (hg₁ : gain ≤ 1/2)
    (hM : 1 ≤ M) (x : E) (hI : Integrable (fun v => ‖a v-b v‖^2) μ)
    (hCouple : (∫ v, ‖a v-b v‖^2 ∂μ) ≤ (gain*e^3*(M+√(Module.finrank ℝ E:ℝ)))^2) :
    eventTV ((whitened μ a ξ).map (readPhysical x gain ξ))
      ((whitened μ b ξ).map (readPhysical x gain ξ)) ≤ e^2*M := by
  have hTV := physical_pair_tv μ a b ha hb hξ x gain hI
  have hr := Real.sqrt_le_sqrt hCouple
  have hM0 : 0 ≤ M := by linarith
  rw [Real.sqrt_sq (by positivity)] at hr
  have hPay := pay_noise_and_dimension he he₁ hξ hR hN hsmall hM
  calc
    _ ≤ √(1+ξ⁻¹)*(gain*e^3*(M+√(Module.finrank ℝ E:ℝ)))/2 := hTV.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)) (by norm_num))
    _ = (gain/2*e^2)*(e*√(1+ξ⁻¹)*(M+√(Module.finrank ℝ E:ℝ))) := by ring
    _ ≤ (gain/2*e^2)*(4*M) := mul_le_mul_of_nonneg_left hPay (by positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hg₁ (show 0 ≤ 2*e^2*M by positivity)
      nlinarith only [hh]

end
end ColdStartV13.VisitPhysicalSharpTV
