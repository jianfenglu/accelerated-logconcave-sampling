import ColdStartV13.ClockSurvivalTablePrice
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

namespace ColdStartV13.VisitInitialLengthAvPrimitive
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthOmega ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitGaussianDirection
open scoped ENNReal
noncomputable section

theorem length_support (d step : ℕ) : ∀ᵐ s ∂law d step,s∈Icc (0:ℝ) hi := by
  change ∀ᵐ s ∂(baseMeasure d).map (sample step),s∈Icc (0:ℝ) hi
  apply (ae_map_iff (p:=fun s : ℝ=>s∈Icc (0:ℝ) hi)
    (sample_measurable step).aemeasurable measurableSet_Icc).mpr
  exact ae_of_all _ (fun ω=>sampleLength_small (readScalar ω step 0) (readScalar ω step 1))

theorem av_primitive (d step : ℕ) (k : ℝ→ℝ≥0∞) (hk : Measurable k) :
    (∫⁻ s,(∫⁻ r in Ioo (0:ℝ) s,k r) ∂law d step)=
      ∫⁻ r,k r ∂survivalMeasure d step := by
  let μ := law d step
  let ν := volume.restrict (Ioo 0 hi)
  let F := fun s r=>(Iio s).indicator k r
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun w : ℝ×ℝ=>if w.2<w.1 then k w.2 else 0)
    exact (hk.comp measurable_snd).ite (measurableSet_lt measurable_snd measurable_fst)
      measurable_const
  calc
    _ = ∫⁻ s,∫⁻ r,F s r ∂ν ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [length_support d step] with s hs
      change (∫⁻ r in Ioo (0:ℝ) s,k r)=∫⁻ r in Ioo (0:ℝ) hi,(Iio s).indicator k r
      have he : Iio s ∩ Ioo (0:ℝ) hi=Ioo (0:ℝ) s := by
        ext r
        change (r<s ∧ (0:ℝ)<r ∧ r<hi) ↔ (0:ℝ)<r ∧ r<s
        exact ⟨fun h=>⟨h.2.1,h.1⟩,fun h=>⟨h.2,h.1,h.2.trans_le hs.2⟩⟩
      rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,he]
    _ = ∫⁻ r,∫⁻ s,F s r ∂μ ∂ν := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ r,ENNReal.ofReal (timeWeight d step r)*k r ∂ν := by
      apply lintegral_congr
      intro r
      rw [show (fun s=>F s r)=(Ioi r).indicator (fun _=>k r) from funext fun _=>rfl,
        lintegral_indicator measurableSet_Ioi,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      rw [timeWeight,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact mul_comm _ _
    _ = _ := by
      unfold survivalMeasure
      exact (lintegral_withDensity_eq_lintegral_mul ν
        (timeWeight_measurable d step).ennreal_ofReal hk).symm

#print axioms length_support
#print axioms av_primitive
end
end ColdStartV13.VisitInitialLengthAvPrimitive
