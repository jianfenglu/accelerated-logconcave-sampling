import ColdStartV13.VisitLengthDensity

/-!
# Common length average and its equality to a survival-weighted integral

The identity is for the actual controller law. The boundedness envelope
is needed only for Bochner Fubini; the observable need not be continuous.
-/

namespace ColdStartV13.VisitLengthOmega

open MeasureTheory Set Real
open VisitLengthDensity VisitLengthHazard VisitGaussianDirection VisitGaussianSupply VisitScheduledDriver

noncomputable section

def timeWeight (d t : ℕ) (r : ℝ) : ℝ := (law d t).real (Ioi r)

def omega (d t : ℕ) (k : ℝ → ℝ) : ℝ :=
  ∫ r in Ioo 0 hi, timeWeight d t r*k r

theorem timeWeight_measurable (d t : ℕ) : Measurable (timeWeight d t) := by
  have h : Antitone (timeWeight d t) :=
    fun _ _ h => measureReal_mono (fun _ hr => h.trans_lt hr)
  exact h.measurable

theorem timeWeight_nonneg (d t : ℕ) (s : ℝ) : 0 ≤ timeWeight d t s :=
  ENNReal.toReal_nonneg

theorem timeWeight_le_one (d t : ℕ) (s : ℝ) : timeWeight d t s ≤ 1 := by
  have h : timeWeight d t s ≤ (law d t).real univ := measureReal_mono (subset_univ _)
  simpa using h

theorem timeWeight_eq_survival {d t : ℕ} {s : ℝ} (hs : s ∈ Ioo lo hi) :
    timeWeight d t s = survivalX (lengthX hi s) := by
  rw [timeWeight,law_real_Ioi,actualSurvival_eq_X (by norm_num [hi])]
  rwa [← lo_eq]

private theorem hi_ae (d t : ℕ) : ∀ᵐ s ∂law d t, s ≤ hi := by
  rw [law,ae_map_iff (sample_measurable t).aemeasurable measurableSet_Iic]
  exact ae_of_all _ fun ω => (sampleLength_small
    (readScalar ω t 0) (readScalar ω t 1)).2

theorem omega_eq_expected_integral (d t : ℕ) (k : ℝ → ℝ) (hk : Measurable k)
    (B : ℝ) (hB : ∀ r, ‖k r‖ ≤ B) :
    (∫ s, (∫ r in Ioo 0 s, k r) ∂law d t) = omega d t k := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 hi)
  let μ := law d t
  let : IsFiniteMeasure ν := ⟨by
    change (volume.restrict (Ioo 0 hi)) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let f : ℝ → ℝ → ℝ := fun s r => (Iio s).indicator k r
  have hf_m : Measurable (Function.uncurry f) := by
    change Measurable (fun x : ℝ × ℝ => if x.2 < x.1 then k x.2 else 0)
    exact hk.comp measurable_snd |>.ite (measurableSet_lt measurable_snd measurable_fst)
      measurable_const
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine Integrable.of_bound hf_m.aestronglyMeasurable B (ae_of_all _ fun x => ?_)
    change ‖(Iio x.1).indicator k x.2‖ ≤ B
    by_cases h : x.2 < x.1
    · rw [indicator_of_mem (show x.2 ∈ Iio x.1 from h)]; exact hB _
    · rw [indicator_of_notMem (show x.2 ∉ Iio x.1 from h),norm_zero]; exact (norm_nonneg (k x.2)).trans (hB _)
  calc
    _ = ∫ s, (∫ r, f s r ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hi_ae d t] with s hs
      change (∫ r in Ioo 0 s, k r) = ∫ r in Ioo 0 hi, (Iio s).indicator k r
      rw [setIntegral_indicator measurableSet_Iio,Ioo_inter_Iio, min_eq_right hs]
    _ = ∫ r, (∫ s, f s r ∂μ) ∂ν := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro r
      have he : (fun s => f s r) = (Ioi r).indicator (fun _ => k r) := by
        funext s
        rfl
      change (∫ s, f s r ∂μ) = timeWeight d t r*k r
      rw [he,integral_indicator measurableSet_Ioi,setIntegral_const]
      rfl

end
end ColdStartV13.VisitLengthOmega
