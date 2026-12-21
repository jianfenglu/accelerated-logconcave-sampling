import ColdStartV13.VisitLengthOmega
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The fundamental theorem for the manuscript's actual random length,
used when integrating the gain derivative of the score pairing. -/
namespace ColdStartV13.VisitOmegaFTC

open MeasureTheory Set Filter
open VisitLengthDensity VisitLengthOmega VisitGaussianDirection VisitScheduledDriver VisitGaussianSupply
noncomputable section

theorem law_ae_mem_support (d t : ℕ) : ∀ᵐ s ∂law d t, s ∈ Icc 0 hi := by
  rw [law]
  apply (ae_map_iff (sample_measurable t).aemeasurable (p := fun s : ℝ => s ∈ Icc 0 hi) measurableSet_Icc).2
  exact ae_of_all _ fun ω => sampleLength_small (readScalar ω t 0) (readScalar ω t 1)

theorem omega_derivative_eq_average_sub (d t : ℕ) {C D : ℝ → ℝ}
    (hC : Continuous C) (hD : Measurable D)
    (B : ℝ) (hB : ∀ r, ‖D r‖ ≤ B)
    (hjet : ∀ r ∈ Ioo 0 hi, HasDerivAt C (D r) r) :
    omega d t D = (∫ s, C s ∂law d t) - C 0 := by
  have hμ : Integrable C (law d t) := by
    have hnorm : ∃ M, ∀ x ∈ Icc 0 hi, ‖C x‖ ≤ M :=
      isCompact_Icc.exists_bound_of_continuousOn hC.continuousOn
    obtain ⟨M, hM⟩ := hnorm
    exact Integrable.of_bound hC.aestronglyMeasurable M
      ((law_ae_mem_support d t).mono hM)
  have heq : (∫ s, C s - C 0 ∂law d t) = (∫ s, C s ∂law d t) - C 0 := by
    rw [integral_sub hμ (integrable_const _)]
    simp
  rw [← omega_eq_expected_integral d t D hD B hB, ← heq]
  apply integral_congr_ae
  filter_upwards [law_ae_mem_support d t] with s hs
  have hk : IntervalIntegrable D volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
    let ν := volume.restrict (Ioc (0 : ℝ) s)
    let : IsFiniteMeasure ν := ⟨by
      change (volume.restrict (Ioc (0 : ℝ) s)) univ < ⊤
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound hD.aestronglyMeasurable B (ae_of_all _ hB)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    hC.continuousOn (fun r hr => hjet r ⟨hr.1, hr.2.trans_le hs.2⟩) hk
  rwa [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo] at h


/-- Iterating length integration costs at most the endpoint length, with no
loss in the survival-weighted curvature measure (v13 §6.2). -/
theorem omega_primitive_le (d t : ℕ) {k : ℝ → ℝ} (hk : Measurable k)
    (B : ℝ) (hB : ∀ r, ‖k r‖ ≤ B) (hk₀ : ∀ r, 0 ≤ k r) :
    omega d t (fun s => ∫ r in Ioo 0 s, k r) ≤ hi * omega d t k := by
  let P := fun s : ℝ => ∫ r in Ioo 0 s, k r
  let w := timeWeight d t
  have hwi : ∀ s, 0 ≤ w s := timeWeight_nonneg d t
  have hwa : Antitone w := fun _ _ h => measureReal_mono (fun _ hr => h.trans_lt hr)
  have boundedIntegral (f : ℝ → ℝ) (hf : Measurable f) {s : ℝ}
      (bf : ∀ r ∈ Ioo 0 s, ‖f r‖ ≤ B) : IntegrableOn f (Ioo 0 s) := by
    let ν := volume.restrict (Ioo 0 s)
    let : IsFiniteMeasure ν := ⟨by
      change (volume.restrict (Ioo (0 : ℝ) s)) univ < ⊤
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound hf.aestronglyMeasurable B
      ((ae_restrict_mem measurableSet_Ioo).mono bf)
  have hki (s : ℝ) : IntegrableOn k (Ioo 0 s) :=
    boundedIntegral k hk fun r _ => hB r
  have hwk (s : ℝ) : IntegrableOn (fun r => w r * k r) (Ioo 0 s) :=
    boundedIntegral _ ((timeWeight_measurable d t).mul hk) fun r _ => by
      change ‖w r * k r‖ ≤ B
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hwi r)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (timeWeight_le_one d t r)).trans (hB r)
  have hp : Monotone P := fun _ _ h =>
    setIntegral_mono_set (hki _) (ae_of_all _ hk₀)
      (Eventually.of_forall fun r hr => ⟨hr.1, hr.2.trans_le h⟩)
  have hpn (s : ℝ) : 0 ≤ P s :=
    integral_nonneg fun r => hk₀ r
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 hi) : w s * P s ≤ omega d t k := by
    change w s * (∫ r in Ioo 0 s, k r) ≤ omega d t k
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ r in Ioo 0 s, w r * k r := by
        refine integral_mono_ae ((hki s).const_mul _) (hwk s) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact mul_le_mul_of_nonneg_right (hwa hr.2.le) (hk₀ r)
      _ ≤ omega d t k :=
        setIntegral_mono_set (hwk _) (ae_of_all _ fun r => mul_nonneg (hwi r) (hk₀ r))
          (Eventually.of_forall fun r hr => ⟨hr.1, hr.2.trans hs.2⟩)
  have hleft : IntegrableOn (fun s => w s * P s) (Ioo 0 hi) := by
    let ν := volume.restrict (Ioo 0 hi)
    let : IsFiniteMeasure ν := ⟨by
      change (volume.restrict (Ioo (0 : ℝ) hi)) univ < ⊤
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound ((timeWeight_measurable d t).mul hp.measurable).aestronglyMeasurable
      (P hi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwi s) (hpn s))]
    exact (mul_le_of_le_one_left (hpn s) (timeWeight_le_one d t s)).trans (hp hs.2.le)
  change (∫ s in Ioo 0 hi, w s * P s) ≤ _
  calc
    _ ≤ ∫ _ in Ioo 0 hi, omega d t k :=
      integral_mono_ae hleft (integrable_const _) ((ae_restrict_mem measurableSet_Ioo).mono hbound)
    _ = _ := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by norm_num [hi])]
      rfl


/-- Exact gain integration after splitting the actual derivative into its
curvature term and error.  In the manuscript the coefficient is
\(t_j+\mathbf d^\top\mathbf w\), independent of the random length. -/
theorem omega_gain_split (d t : ℕ) {C K E : ℝ → ℝ} {a : ℝ}
    (hC : Continuous C) (hK : Measurable K) (hE : Measurable E)
    {BK BE : ℝ} (hBK : ∀ r, ‖K r‖ ≤ BK) (hBE : ∀ r, ‖E r‖ ≤ BE)
    (hjet : ∀ r ∈ Ioo 0 hi, HasDerivAt C (a * K r + E r) r) :
    a * omega d t K = (∫ s, C s ∂law d t) - C 0 - omega d t E := by
  let μ := volume.restrict (Ioo (0 : ℝ) hi)
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (Ioo (0 : ℝ) hi)) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hw (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ r, ‖f r‖ ≤ M) :
      Integrable (fun r => timeWeight d t r * f r) μ := by
    refine Integrable.of_bound ((timeWeight_measurable d t).mul hf).aestronglyMeasurable M
      (ae_of_all _ fun r => ?_)
    change ‖timeWeight d t r * f r‖ ≤ M
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (timeWeight_nonneg d t r)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (timeWeight_le_one d t r)).trans (hM r)
  have h := omega_derivative_eq_average_sub d t hC ((measurable_const.mul hK).add hE)
    (‖a‖ * BK + BE) (fun r => by
      change ‖a * K r + E r‖ ≤ _
      exact (norm_add_le _ _).trans (add_le_add (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hBK r) (norm_nonneg a)) (hBE r))) hjet
  have hsplit : omega d t (fun r => a * K r + E r) =
      a * omega d t K + omega d t E := by
    unfold omega
    change (∫ r, timeWeight d t r * (a * K r + E r) ∂μ) =
      a * (∫ r, timeWeight d t r * K r ∂μ) + ∫ r, timeWeight d t r * E r ∂μ
    have hfun : (fun r => timeWeight d t r * (a * K r + E r)) =
        fun r => a * (timeWeight d t r * K r) + timeWeight d t r * E r := by
      funext r
      ring
    rw [hfun, integral_add ((hw K hK BK hBK).const_mul a) (hw E hE BE hBE), integral_const_mul]
  change omega d t (fun r => a * K r + E r) = _ at h
  rw [hsplit] at h
  linarith

end
end ColdStartV13.VisitOmegaFTC
