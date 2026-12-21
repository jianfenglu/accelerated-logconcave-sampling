import ColdStartV13.ClockSurvivalTablePrice
import ColdStartV13.VisitInitialLengthAvPrimitive
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual sampled-length averaging of a nonnegative cost accrued
along the gain path. Tonelli pays exactly the manuscript's survival
measure, without an integrability assumption on individual paths. -/
namespace ColdStartV13.VisitMeanForcePositiveSurvival
open Set MeasureTheory
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthOmega
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support av_primitive)
open ColdStartV13.ClockSurvivalTablePrice
open scoped ENNReal
noncomputable section

theorem exact_length (d step : ℕ) (F : ℝ→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻s,(∫⁻t in Ioc (0:ℝ) s,F t) ∂law d step) = ∫⁻t,F t ∂survivalMeasure d step := by
  simp_rw [←restrict_Ioo_eq_restrict_Ioc]
  exact av_primitive d step F hF

theorem paid {A : Type*} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
    (d step : ℕ) (F : ℝ×A→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻s,∫⁻a,ENNReal.ofReal s*(∫⁻t in Ioc (0:ℝ) s,F (t,a)) ∂ν ∂law d step) ≤
      ENNReal.ofReal hi*(∫⁻t,∫⁻a,F (t,a) ∂ν ∂survivalMeasure d step) := by
  let G := fun t : ℝ => ∫⁻a,F (t,a) ∂ν
  have hG : Measurable G := hF.lintegral_prod_right'
  calc
    _ ≤ ∫⁻s, ENNReal.ofReal hi*(∫⁻t in Ioc (0:ℝ) s,G t) ∂law d step := by
      apply lintegral_mono_ae
      filter_upwards [length_support d step] with s hs
      have hSwap : (∫⁻a,(∫⁻t in Ioc (0:ℝ) s,F (t,a)) ∂ν) =
          ∫⁻t in Ioc (0:ℝ) s,∫⁻a,F (t,a) ∂ν :=
        lintegral_lintegral_swap (hF.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
      change (∫⁻a,ENNReal.ofReal s*(∫⁻t in Ioc (0:ℝ) s,F (t,a)) ∂ν) ≤
        ENNReal.ofReal hi*(∫⁻t in Ioc (0:ℝ) s,∫⁻a,F (t,a) ∂ν)
      rw [←hSwap,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono (fun _=>mul_le_mul' (ENNReal.ofReal_le_ofReal hs.2) le_rfl)
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,exact_length d step G hG]

end
end ColdStartV13.VisitMeanForcePositiveSurvival
#print axioms ColdStartV13.VisitMeanForcePositiveSurvival.exact_length
#print axioms ColdStartV13.VisitMeanForcePositiveSurvival.paid
