import ColdStartV13.VisitLengthOmega

/-!
# The length-average inequality in (6.1)

This is the exact scalar comparison with the actual sampled-length
law, after specifying the uniform bound B on the observable k.
The slope is defined by its almost-everywhere representative (zero
outside the length support).
-/

namespace ColdStartV13.VisitLengthEnds

open MeasureTheory Set Real
open VisitLengthDensity VisitLengthOmega VisitLengthHazard VisitLengthBounds

noncomputable section

def absSlope : ℝ → ℝ := (Ioo lo hi).indicator
  (fun r => |slopeFormula (lengthX hi r)|)

theorem absSlope_measurable : Measurable absSlope := by
  apply Measurable.indicator _ measurableSet_Ioo
  unfold slopeFormula precision lengthX
  fun_prop

theorem absSlope_eq {r : ℝ} (hr : r ∈ Ioo lo hi) :
    absSlope r = |deriv (interiorDensity hi) r| := by
  rw [absSlope,indicator_of_mem hr]
  have hh : r ∈ Ioo ((1/16:ℝ)/2) (1/16) := by
    change r ∈ Ioo (hi/2) hi
    rwa [← lo_eq]
  rw [hi,(interiorDensity_deriv hh).deriv]

theorem absSlope_nonneg (r : ℝ) : 0 ≤ absSlope r := by
  by_cases h : r ∈ Ioo lo hi
  · rw [absSlope_eq h]; exact abs_nonneg _
  · simp [absSlope,h]

def cutoffConstant (L : ℝ) : ℝ := 14400*(64*L)^4
def tailConstant (L : ℝ) : ℝ := 5529600*exp 1*(2:ℝ)^(-30*L)

theorem pointwise_length_comparison (d t : ℕ) {L : ℝ} (hL : 0 ≤ L) (r : ℝ) :
    density r+absSlope r ≤ cutoffConstant L * timeWeight d t r + tailConstant L := by
  have hc : 0 ≤ cutoffConstant L * timeWeight d t r :=
    mul_nonneg (by unfold cutoffConstant; positivity) (timeWeight_nonneg d t r)
  have hT : 0 ≤ tailConstant L := by unfold tailConstant; positivity
  by_cases hr : r ∈ Ioo lo hi
  · rw [density,indicator_of_mem hr,absSlope_eq hr,timeWeight_eq_survival hr]
    have hs : r ∈ Ioo ((1/16:ℝ)/2) (1/16) := by
      change r ∈ Ioo (hi/2) hi
      rwa [← lo_eq]
    rw [hi]
    by_cases h : precision (lengthX (1/16) r) ≤ 64*L
    · exact (cutoff_density_slope hs h).trans (le_add_of_nonneg_right hT)
    · rw [timeWeight_eq_survival hr,hi] at hc
      exact (tail_density_slope_dyadic hs hL (le_of_not_ge h)).trans (le_add_of_nonneg_left hc)
  · simp only [absSlope,density,indicator_of_notMem hr,zero_add]
    exact add_nonneg hc hT

theorem law_integral_eq_length_density (d t : ℕ) (k : ℝ → ℝ) :
    (∫ s, k s ∂law d t) = ∫ r in Ioo 0 hi, density r*k r := by
  rw [law_eq_density,
    integral_withDensity_eq_integral_toReal_smul density_measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) k]
  simp only [ENNReal.toReal_ofReal (density_nonneg _),smul_eq_mul]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  have hn : r ∉ Ioo lo hi :=
    fun h => hr ⟨(by norm_num [lo] : (0:ℝ) < lo).trans h.1,h.2⟩
  rw [density,indicator_of_notMem hn,zero_mul]

private theorem integrable_bounded (f : ℝ → ℝ) (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) : IntegrableOn f (Ioo 0 hi) := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 hi)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  exact Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)

theorem length_average_bound (d t : ℕ) (k : ℝ → ℝ) (hk : Measurable k)
    {B L : ℝ} (hL : 0 ≤ L) (h₀ : ∀ r, 0 ≤ k r) (hB : ∀ r, k r ≤ B) :
    (∫ s, k s ∂law d t)+(∫ r in Ioo 0 hi, absSlope r*k r) ≤
      cutoffConstant L*omega d t k + hi*tailConstant L*B := by
  have hT₀ : 0 ≤ tailConstant L := by unfold tailConstant; positivity
  have hAll : ∀ r, density r+absSlope r ≤ 5529600*exp 1 := by
    intro r
    have h := pointwise_length_comparison d t (L:=0) le_rfl r
    norm_num [cutoffConstant,tailConstant] at h
    exact h
  have hD : IntegrableOn (fun r => density r*k r) (Ioo 0 hi) := by
    refine integrable_bounded _ (density_measurable.mul hk) (B:=5529600*exp 1*B) fun r => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (density_nonneg r) (h₀ r))]
    apply mul_le_mul _ (hB r) (h₀ r) (by positivity)
    linarith [hAll r,absSlope_nonneg r]
  have hS : IntegrableOn (fun r => absSlope r*k r) (Ioo 0 hi) := by
    refine integrable_bounded _ (absSlope_measurable.mul hk) (B:=5529600*exp 1*B) fun r => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (absSlope_nonneg r) (h₀ r))]
    apply mul_le_mul _ (hB r) (h₀ r) (by positivity)
    linarith [hAll r,density_nonneg r]
  have hΩ : IntegrableOn (fun r => timeWeight d t r*k r) (Ioo 0 hi) := by
    refine integrable_bounded _ ((timeWeight_measurable d t).mul hk) (B:=B) fun r => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (timeWeight_nonneg d t r) (h₀ r))]
    exact (mul_le_of_le_one_left (h₀ r) (timeWeight_le_one d t r)).trans (hB r)
  have hC : IntegrableOn (fun _ : ℝ => tailConstant L*B) (Ioo 0 hi) :=
    integrable_bounded _ measurable_const fun _ => le_rfl
  rw [law_integral_eq_length_density,← integral_add hD hS]
  calc
    _ ≤ ∫ r in Ioo 0 hi, (cutoffConstant L*(timeWeight d t r*k r) + tailConstant L*B) := by
      apply integral_mono (hD.add hS) ((hΩ.const_mul _).add hC)
      intro r
      have h := mul_le_mul_of_nonneg_right (pointwise_length_comparison d t hL r) (h₀ r)
      have h' := mul_le_mul_of_nonneg_left (hB r) hT₀
      change density r*k r + absSlope r*k r ≤
        cutoffConstant L*(timeWeight d t r*k r) + tailConstant L*B
      calc
        _ = (density r+absSlope r)*k r := by ring
        _ ≤ _ := h
        _ ≤ _ := by nlinarith
    _ = _ := by
      rw [integral_add (hΩ.const_mul _) hC,integral_const_mul,setIntegral_const]
      congr 1
      rw [measureReal_def,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (by norm_num [hi]),
        smul_eq_mul]
      ring

end
end ColdStartV13.VisitLengthEnds
