import ColdStartV13.VisitMomentumClock

/-! The distinct scaled-gain family on the two-projection interpolation.
Its multiplicative gain perturbation cancels exactly from the OU clock
but not from the observation noise. -/
namespace ColdStartV13.VisitScaledPrecisionGain
open Real Set MeasureTheory
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitSparePrecisionSpeed
open scoped ENNReal
noncomputable section

def scaledGain (χ h p : ℝ) : ℝ := √(1+χ*h^2)*√(p/(1+p))

def scaledNoise (χ h p : ℝ) : ℝ := 1-(scaledGain χ h p)^2

theorem scaled_gain_sq {χ h p : ℝ} (hχ : 0 ≤ χ) (hp : 10 ≤ p) :
    (scaledGain χ h p)^2 = (1+χ*h^2)*(p/(1+p)) := by
  have hp₀ : 0 ≤ p := by linarith
  have hD : 0 ≤ 1+p := by linarith
  rw [scaledGain,mul_pow,sq_sqrt (by positivity),sq_sqrt (div_nonneg hp₀ hD)]

theorem scaled_gain_bounds {χ h p : ℝ} (hχ : 0 ≤ χ) (hχ₁ : χ ≤ 128/127)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (hp : 10 ≤ p) (hWin : h*(p+2) ≤ 3/2) :
    0 < scaledGain χ h p ∧ 10/11 ≤ (scaledGain χ h p)^2 ∧
      3/(4*(1+p)) ≤ scaledNoise χ h p ∧
      (scaledNoise χ h p)⁻¹ ≤ 1+2*p := by
  have hD : 0 < 1+p := by linarith
  have hp₀ : 0 < p := by linarith
  have hS : 1 ≤ 1+χ*h^2 := by linarith [mul_nonneg hχ (sq_nonneg h)]
  have hScale : 0 < 1+χ*h^2 := by linarith
  have hG : 0 < scaledGain χ h p := by unfold scaledGain; positivity
  have hβ : 10/11 ≤ p/(1+p) := by apply (le_div_iff₀ hD).mpr; linarith
  have hβ₀ : 0 ≤ p/(1+p) := by positivity
  have hhP : h*p ≤ 3/2 := by nlinarith
  have hχh : χ*h ≤ 1/8 := calc
    _ ≤ (128/127)*(1/10) := mul_le_mul hχ₁ hh₁ hh (by norm_num)
    _ ≤ _ := by norm_num
  have hρ : χ*h^2*p ≤ 1/4 := by
    have hq := mul_le_mul hχh hhP (mul_nonneg hh hp₀.le) (by norm_num : 0 ≤ (1/8:ℝ))
    nlinarith
  have hN : scaledNoise χ h p = (1-χ*h^2*p)/(1+p) := by
    rw [scaledNoise,scaled_gain_sq hχ hp]
    field_simp
    ring
  have hN₀ : 3/(4*(1+p)) ≤ scaledNoise χ h p := by
    rw [hN,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  have hP₀ : 0 < 3/(4*(1+p)) := by positivity
  refine ⟨hG,?_,hN₀,?_⟩
  · rw [scaled_gain_sq hχ hp]
    exact hβ.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hS hβ₀)
  · have hM : (3/(4*(1+p)))⁻¹ ≤ 1+2*p := by
      rw [inv_div]
      exact (div_le_iff₀ (by norm_num)).mpr (by linarith)
    exact (inv_anti₀ hP₀ hN₀).trans hM

theorem scaled_clock_eq {χ h v p : ℝ} (hχ : 0 ≤ χ) (hp : 10 ≤ p) (hv : 10 ≤ v) :
    log (scaledGain χ h v)-log (scaledGain χ h p) = ouPrecisionClock 0 v p := by
  have hS : 0 < 1+χ*h^2 := by positivity
  have hP : 0 < p/(1+p) := by
    have : 0 < p := by linarith
    positivity
  have hV : 0 < v/(1+v) := by
    have : 0 < v := by linarith
    positivity
  unfold scaledGain ouPrecisionClock spareLogGain spareVariance
  rw [log_mul (sqrt_pos.mpr hS).ne' (sqrt_pos.mpr hV).ne',
    log_mul (sqrt_pos.mpr hS).ne' (sqrt_pos.mpr hP).ne']
  simp only [sub_zero,sqrt_one,div_one]
  ring

theorem scaled_clock_transfer {χ h v a b : ℝ} (hχ : 0 ≤ χ)
    (ha : 10 ≤ a) (hb : a ≤ b) (hbv : b < v) (g : ℝ → ℝ≥0∞) :
    (∫⁻ p in Icc a b, g (log (scaledGain χ h v)-log (scaledGain χ h p))) ≤
      ENNReal.ofReal (8*v^2)*(∫⁻ t in Ioi (0:ℝ), g t) := by
  rw [show (∫⁻ p in Icc a b, g (log (scaledGain χ h v)-log (scaledGain χ h p))) =
      ∫⁻ p in Icc a b, g (ouPrecisionClock 0 v p) from by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro p hp
    change g (log (scaledGain χ h v)-log (scaledGain χ h p)) = g (ouPrecisionClock 0 v p)
    rw [scaled_clock_eq hχ (ha.trans hp.1) ((ha.trans hb).trans hbv.le)] ]
  exact clock_lintegral_transfer (by norm_num : 0 ≤ (0:ℝ)) (by norm_num) ha hb hbv g

end
end ColdStartV13.VisitScaledPrecisionGain

open ColdStartV13.VisitScaledPrecisionGain
#print axioms scaled_gain_bounds
#print axioms scaled_clock_transfer
