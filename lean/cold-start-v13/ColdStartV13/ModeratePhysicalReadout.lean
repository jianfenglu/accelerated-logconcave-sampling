import ColdStartV13.ModeratePhysicalTV
import ColdStartV13.ModerateFinalBudget

namespace ColdStartV13.ModeratePhysicalReadout

open Real MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.ApproxLMCTransfer ColdStartV13.TVTransfer
open ColdStartV13.ModeratePhysicalTV ColdStartV13.ModerateFinalBudget
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X]

/-- The mathematical whitened pair is exactly the two actual independent
Gaussian additions in the source, not just an equivalent variance bound. -/
theorem physical_pair_realized (μ : Measure X) [IsProbabilityMeasure μ] (a : X → E) (ha : Measurable a)
    {ξ : ℝ} (hξ : 0 < ξ) (x : E) (gain : ℝ) :
    (whitened μ a ξ).map (readPhysical x gain ξ) =
      ((μ.prod (stdGaussian E)).prod (stdGaussian E)).map
        (fun w => (x+gain • (a w.1.1+w.1.2),
          (√(1+ξ))⁻¹ • (a w.1.1+√ξ • w.2))) := by
  let G := fun w : X×E => (w.1,a w.1+w.2)
  have hG : Measurable G := by unfold G; fun_prop
  have h1 : gaussianJoint μ a 1 = (μ.prod (stdGaussian E)).map G := by
    simp only [gaussianJoint,Real.sqrt_one,one_smul,G]
  have h2 := Measure.map_prod_map (μ.prod (stdGaussian E)) (stdGaussian E) hG measurable_id
  rw [Measure.map_id] at h2
  unfold whitened
  rw [gaussianJoint, h1,h2,
    Measure.map_map (by unfold readPhysical; fun_prop) (by fun_prop),
    Measure.map_map (by unfold readPhysical; fun_prop) (by fun_prop)]
  congr 1
  funext w
  simp only [Function.comp_apply,G,readPhysical,Real.sqrt_one,one_smul]
  congr 1
  change (√ξ/√(1+ξ)) • ((√ξ)⁻¹ • a w.1.1 + w.2) = _
  rw [smul_add,smul_smul,smul_add,smul_smul]
  have h : (√ξ/√(1+ξ))*(√ξ)⁻¹ = (√(1+ξ))⁻¹ := by
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (Real.sqrt_pos.2 hξ).ne',one_mul]
  rw [h,div_eq_mul_inv,mul_comm (√ξ)]

theorem source_two_noise_growth {e ξ N R : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (hξ : 0 < ξ) (hR : 0 ≤ R)
    (hN : ξ⁻¹ ≤ N) (hsmall : N+R ≤ e^(-(1/16:ℝ))) :
    √(1+ξ⁻¹)*e/2 ≤ 1 := by
  have hG := small_growth_inverse_sqrt he he₁ hsmall
  have h : ξ⁻¹ ≤ (√e)⁻¹ := hN.trans (by linarith only [hR,hG])
  have hη : e ≤ √e := by
    have hz := Real.sq_sqrt he.le
    have hu : √e ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt he₁
    nlinarith only [hz,mul_nonneg (Real.sqrt_nonneg e) (sub_nonneg.mpr hu)]
  have h₁ : e*ξ⁻¹ ≤ 1 := by
    calc
      _ ≤ √e*(√e)⁻¹ := mul_le_mul hη h (by positivity) (by positivity)
      _ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 he).ne'
  have h₂ := mul_le_mul_of_nonneg_left h₁ he.le
  have hE2 := pow_le_pow_left₀ he.le he₁ 2
  have hsq : e^2*(1+ξ⁻¹) ≤ 4 := by nlinarith only [h₂,hE2,he₁]
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq he.le,
    show √(4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]] at hroot
  linarith only [hroot]

theorem physical_local_tv (μ : Measure X) [IsProbabilityMeasure μ]
    (a b : X → E) (ha : Measurable a) (hb : Measurable b) {e ξ N R gain M : ℝ}
    (he : 0 < e) (he₁ : e ≤ 1) (hξ : 0 < ξ) (hR : 0 ≤ R)
    (hN : ξ⁻¹ ≤ N) (hsmall : N+R ≤ e^(-(1/16:ℝ))) (hg : 0 ≤ gain) (hg₁ : gain ≤ 1)
    (hM : 0 ≤ M) (x : E)
    (hI : Integrable (fun v => ‖a v-b v‖^2) μ)
    (hCouple : (∫ v, ‖a v-b v‖^2 ∂μ) ≤ (gain*e^3*M)^2) :
    eventTV ((whitened μ a ξ).map (readPhysical x gain ξ))
      ((whitened μ b ξ).map (readPhysical x gain ξ)) ≤ e^2*M := by
  have hTV := physical_pair_tv μ a b ha hb hξ x gain hI
  have hr := Real.sqrt_le_sqrt hCouple
  rw [Real.sqrt_sq (by positivity)] at hr
  have hC := source_two_noise_growth he he₁ hξ hR hN hsmall
  calc
    _ ≤ √(1+ξ⁻¹)*(gain*e^3*M)/2 := hTV.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)) (by norm_num))
    _ = (√(1+ξ⁻¹)*e/2)*(gain*e^2*M) := by ring
    _ ≤ 1*(1*e^2*M) := mul_le_mul hC
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg₁ (sq_nonneg _)) hM)
      (by positivity) (by norm_num)
    _ = _ := by ring

end
end ColdStartV13.ModeratePhysicalReadout
