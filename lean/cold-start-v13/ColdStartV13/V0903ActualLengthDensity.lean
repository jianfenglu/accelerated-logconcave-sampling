import ColdStartV13.VisitLengthEnds
import ColdStartV13.StandardAxiomAudit

/-! The manuscript's integration-by-parts window is the native sampled
length density, including its true zero values at the two endpoints. -/
namespace ColdStartV13.V0903ActualLengthWindow

open Set Filter Real MeasureTheory Topology
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthHazard
open ColdStartV13.VisitLengthBounds ColdStartV13.VisitLengthEnds
noncomputable section

private def envelope (s : ℝ) : ℝ :=
  384 * exp 1 * lengthX hi s * (1 - lengthX hi s ^ 2)

theorem lo_lt_hi : lo < hi := by norm_num [lo, hi]

theorem density_lo : density lo = 0 := by simp [density]
theorem density_hi : density hi = 0 := by simp [density]

private theorem envelope_lo : envelope lo = 0 := by
  norm_num [envelope, lengthX, lo, hi]
private theorem envelope_hi : envelope hi = 0 := by
  norm_num [envelope, lengthX, hi]

private theorem le_envelope (s : ℝ) (hs : s ∈ Icc lo hi) : density s ≤ envelope s := by
  by_cases h : s ∈ Ioo lo hi
  · have hI : s ∈ Ioo ((1/16:ℝ)/2) (1/16) := by
      change s ∈ Ioo (hi/2) hi
      rwa [← lo_eq]
    let x := lengthX hi s
    let z := precision x
    have hx : 0 < x ∧ x < 1 := lengthX_interval (by norm_num [hi]) hI
    have hy : 0 < 1-x^2 := sub_pos.mpr (by nlinarith [hx.1,hx.2])
    have hz : 0 ≤ z := (zero_le_one.trans (precision_ge_one hx.1.le hx.2))
    have he := pow_div_factorial_le_exp z hz 3
    have he' : z^3 ≤ 6*exp z := by norm_num at he; linarith
    have hb : z^3 * exp (-z) ≤ 6 := by
      calc
        _ ≤ (6*exp z)*exp (-z) := mul_le_mul_of_nonneg_right he' (exp_nonneg _)
        _ = 6 := by rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]
    have hid : z^3*(1-x^2) = z^2 := by
      dsimp [z,precision]
      field_simp [hy.ne']
    have hform : density s = 64*x*z^2*exp (1-z) := by
      rw [density, indicator_of_mem h, hi, interiorDensity_eq_lengthDensity hI]
      rfl
    calc
      density s = (z^3*exp (-z))*(64*exp 1*x*(1-x^2)) := by
        rw [hform, show exp (1-z) = exp 1*exp (-z) by rw [sub_eq_add_neg, exp_add]]
        calc
          _ = z^2*(64*exp 1*x)*exp (-z) := by ring
          _ = (z^3*(1-x^2))*(64*exp 1*x)*exp (-z) := by rw [hid]
          _ = _ := by ring
      _ ≤ 6*(64*exp 1*x*(1-x^2)) :=
        mul_le_mul_of_nonneg_right hb (mul_nonneg (mul_nonneg (by positivity) hx.1.le) hy.le)
      _ = envelope s := by unfold envelope x; ring
  · have e : s = lo ∨ s = hi := by
      by_cases h₀ : lo < s
      · exact Or.inr (le_antisymm hs.2 (not_lt.mp (fun h₁ => h ⟨h₀,h₁⟩)))
      · exact Or.inl (le_antisymm (not_lt.mp h₀) hs.1)
    rcases e with rfl|rfl
    · rw [density_lo,envelope_lo]
    · rw [density_hi,envelope_hi]

theorem continuousOn_density : ContinuousOn density (Icc lo hi) := by
  intro s hs
  by_cases h : s ∈ Ioo lo hi
  · have hI : s ∈ Ioo ((1/16:ℝ)/2) (1/16) := by
      change s ∈ Ioo (hi/2) hi
      rwa [← lo_eq]
    have hC : ContinuousAt (interiorDensity hi) s := (interiorDensity_deriv hI).continuousAt
    have he : density =ᶠ[𝓝 s] interiorDensity hi := by
      filter_upwards [Ioo_mem_nhds h.1 h.2] with t ht
      rw [density,indicator_of_mem ht]
    exact (hC.congr_of_eventuallyEq he).continuousWithinAt
  · have e : s = lo ∨ s = hi := by
      by_cases h₀ : lo < s
      · exact Or.inr (le_antisymm hs.2 (not_lt.mp (fun h₁ => h ⟨h₀,h₁⟩)))
      · exact Or.inl (le_antisymm (not_lt.mp h₀) hs.1)
    have hP : Continuous envelope := by unfold envelope lengthX; fun_prop
    have hz : density s = 0 ∧ envelope s = 0 := by
      rcases e with rfl|rfl
      · exact ⟨density_lo,envelope_lo⟩
      · exact ⟨density_hi,envelope_hi⟩
    change Tendsto density (𝓝[Icc lo hi] s) (𝓝 (density s))
    rw [hz.1]
    have ht : Tendsto envelope (𝓝[Icc lo hi] s) (𝓝 (0:ℝ)) := by
      rw [← hz.2]
      exact hP.continuousWithinAt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall density_nonneg) (by
        filter_upwards [self_mem_nhdsWithin] with r hr using le_envelope r hr)

/-- Signed derivative on the true open support, zero off the support. -/
def densitySlope : ℝ → ℝ := (Ioo lo hi).indicator (fun r => slopeFormula (lengthX hi r))

theorem densitySlope_abs (r : ℝ) : |densitySlope r| = absSlope r := by
  by_cases h : r ∈ Ioo lo hi
  · rw [densitySlope, absSlope, indicator_of_mem h, indicator_of_mem h]
  · rw [densitySlope, absSlope, indicator_of_notMem h, indicator_of_notMem h, abs_zero]

theorem densitySlope_integrable : IntervalIntegrable densitySlope volume lo hi := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le lo_lt_hi.le).2
  let : IsFiniteMeasure (volume.restrict (Ioo lo hi)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hm : Measurable densitySlope := by
    apply Measurable.indicator _ measurableSet_Ioo
    unfold slopeFormula precision lengthX
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (5529600*exp 1) (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, densitySlope_abs]
  have H := pointwise_length_comparison 0 0 (L:=0) le_rfl r
  norm_num [cutoffConstant,tailConstant] at H
  linarith [density_nonneg r]

theorem hasDerivAt_density {s : ℝ} (h : s ∈ Ioo lo hi) :
    HasDerivAt density (densitySlope s) s := by
  have hI : s ∈ Ioo ((1/16:ℝ)/2) (1/16) := by
    change s ∈ Ioo (hi/2) hi
    rwa [← lo_eq]
  rw [densitySlope, indicator_of_mem h]
  refine (interiorDensity_deriv hI).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h.1 h.2] with t ht
  rw [density,indicator_of_mem ht,hi]

end
end ColdStartV13.V0903ActualLengthWindow

#assert_standard_axioms ColdStartV13.V0903ActualLengthWindow.continuousOn_density
#assert_standard_axioms ColdStartV13.V0903ActualLengthWindow.hasDerivAt_density
#assert_standard_axioms ColdStartV13.V0903ActualLengthWindow.densitySlope_integrable
