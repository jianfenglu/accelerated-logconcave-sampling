import ColdStartV13.ClockSurvivalTablePrice
import ColdStartV13.ClockScheduledHstarPrice
/-! Averaging the increasing-coefficient cost over its actual survival
bracket: one initial length integral, or a family of local [0,1] reductions. -/
namespace ColdStartV13.VisitCoefficientSurvival
open MeasureTheory Set
open ColdStartV13.ClockSurvivalTablePrice ColdStartV13.VisitLengthOmega
open ColdStartV13.VisitLengthDensity
open scoped ENNReal
noncomputable section

theorem omega_primitive (d step : ℕ) (k : ℝ→ℝ≥0∞) :
    (∫⁻ s, (∫⁻ r in Ioo (0:ℝ) s,k r) ∂survivalMeasure d step) ≤
      ENNReal.ofReal hi * (∫⁻ r,k r ∂survivalMeasure d step) := by
  let w := fun s => ENNReal.ofReal (timeWeight d step s)
  have hw : Measurable w := (timeWeight_measurable d step).ennreal_ofReal
  have hfin : ∀ s, w s<⊤ := fun _ => ENNReal.ofReal_lt_top
  have hanti : Antitone w := fun _ _ h => ENNReal.ofReal_le_ofReal (measureReal_mono (fun _ hr => h.trans_lt hr))
  let μ : Measure ℝ := volume.restrict (Ioo 0 hi)
  have he (F : ℝ→ℝ≥0∞) : (∫⁻ r, F r ∂survivalMeasure d step) = ∫⁻ r, w r*F r ∂μ :=
    lintegral_withDensity_eq_lintegral_mul_non_measurable μ hw (ae_of_all _ hfin) F
  rw [he,he]
  have ha (s : ℝ) (hs : s∈Ioo (0:ℝ) hi) : w s * (∫⁻ r in Ioo (0:ℝ) s,k r) ≤ ∫⁻ r, w r*k r ∂μ := by
    rw [← lintegral_const_mul' _ _ (hfin s).ne]
    calc
      _ ≤ ∫⁻ r in Ioo (0:ℝ) s,w r*k r := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact mul_le_mul_left (hanti hr.2.le) _
      _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_right hs.2.le)
  calc
    _ ≤ ∫⁻ _ : ℝ, (∫⁻ r,w r*k r ∂μ) ∂μ := lintegral_mono_ae <|
      (ae_restrict_mem measurableSet_Ioo).mono (fun s hs => ha s hs)
    _ = _ := by simp [μ,lintegral_const,Real.volume_Ioo,mul_comm]

theorem omega_local_Fubini (d step : ℕ) (K : ℝ→ℝ→ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) {T : ℝ≥0∞}
    (hT : ∀ u∈Ioo (0:ℝ) 1, (∫⁻ s, K s u ∂survivalMeasure d step) ≤ T) :
    (∫⁻ s, (∫⁻ u in Ioo (0:ℝ) 1, K s u) ∂survivalMeasure d step) ≤ T := by
  let σ := survivalMeasure d step
  let : IsFiniteMeasure σ := ⟨(survivalMeasure_mass_le_one d step).trans_lt ENNReal.one_lt_top⟩
  change (∫⁻ s, (∫⁻ u in Ioo (0:ℝ) 1, K s u) ∂σ) ≤ T
  rw [lintegral_lintegral_swap hK.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : ℝ in Ioo (0:ℝ) 1, T := lintegral_mono_ae <|
      (ae_restrict_mem measurableSet_Ioo).mono (fun u hu => hT u hu)
    _ = T := by simp [Real.volume_Ioo]
end
end ColdStartV13.VisitCoefficientSurvival
#print axioms ColdStartV13.VisitCoefficientSurvival.omega_primitive
#print axioms ColdStartV13.VisitCoefficientSurvival.omega_local_Fubini
