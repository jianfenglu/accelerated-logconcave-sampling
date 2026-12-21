import ColdStartV13.HeatDensitySourceTail

namespace ColdStartV13.VisitObservedGaussianLower
open MeasureTheory Filter
open ColdStartV13.RelativeDeBruijn ColdStartV13.HeatDensitySourceTail ColdStartV13.HeatEquation ColdStartV13.HeatTail
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A true Gaussian-smoothed probability has a lower Gaussian density
envelope without a prior lower-tail hypothesis. -/
theorem gaussian_lower (p : Measure E) [IsProbabilityMeasure p] {v : ℝ} (hv : 0 < v) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ y, C*Real.exp (-c*‖y‖^2) ≤ density p v y := by
  let c := v⁻¹
  have hc : 0 < c := inv_pos.mpr hv
  let g := fun x : E => Real.exp (-c*‖x‖^2)
  have hi : Integrable g p := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (by fun_prop : Continuous g).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg ‖x‖))
  have hg0 : 0 < ∫ x, g x ∂p := by
    exact integral_exp_pos hi
  have hPref : 0 < prefactor E v := by unfold prefactor; positivity
  refine ⟨prefactor E v * (∫ x, g x ∂p), c,mul_pos hPref hg0,hc,fun y => ?_⟩
  have hW (x : E) : Real.exp (-c*‖y‖^2)*g x ≤ weight v y x := by
    have hN := norm_sub_le x y
    have hS := pow_le_pow_left₀ (norm_nonneg (x-y)) hN 2
    have h : ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
      nlinarith only [hS,sq_nonneg (‖x‖-‖y‖)]
    unfold g weight
    rw [← Real.exp_add,neg_div]
    apply Real.exp_le_exp.mpr
    calc
      -c*‖y‖^2 + -c*‖x‖^2 = -((2*‖x‖^2+2*‖y‖^2)/(2*v)) := by
        dsimp [c]
        field_simp; ring
      _ ≤ -(‖x-y‖^2/(2*v)) :=
        neg_le_neg (div_le_div_of_nonneg_right h (by positivity))
  have hWi : Integrable (weight v y) p := by
    apply (integrable_const (1:ℝ)).mono'
    · unfold weight; fun_prop
    · filter_upwards with x
      unfold weight
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x-y‖)) (by positivity))
  have h := integral_mono (hi.const_mul (Real.exp (-c*‖y‖^2))) hWi hW
  rw [integral_const_mul] at h
  change Real.exp (-c*‖y‖^2)*(∫ x, g x ∂p) ≤ normalizer p v y at h
  unfold density
  convert mul_le_mul_of_nonneg_left h hPref.le using 1
  ring

#print axioms gaussian_lower
end
end ColdStartV13.VisitObservedGaussianLower
