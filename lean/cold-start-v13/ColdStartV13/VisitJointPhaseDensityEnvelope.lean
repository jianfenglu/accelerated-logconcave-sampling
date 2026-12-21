import ColdStartV13.VisitJointPhaseWhite
import ColdStartV13.VisitActualScoreGrowth

/-! The actual joint position/momentum phase in whitened source
coordinates has a positive density and polynomial derivative ratios.
This is the refreshed phase before any later array-coordinate change
or conditional transport. -/
namespace ColdStartV13.VisitJointPhaseDensityEnvelope
open MeasureTheory Set InnerProductSpace
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualScoreGrowth
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatNoiseScore
open ColdStartV13.RelativeDeBruijn
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem heat_density_polynomial_spatial_ratios (ρ : Measure E) [IsProbabilityMeasure ρ]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > (0:ℝ), ∀ v ∈ Icc a b, ∀ y,
      ‖fderiv ℝ (density ρ v) y‖ ≤ C*(1+‖y‖)*density ρ v y ∧
      (∀ e, ‖e‖ = 1 →
        |fderiv ℝ (fderiv ℝ (density ρ v)) y e e| ≤ C*(1+‖y‖)^2*density ρ v y) := by
  obtain ⟨A,hA,hLum⟩ := gaussian_log_score_linear_growth ρ ha hab
  obtain ⟨B,hB,hSecond⟩ := spatial_window_bounds ρ ha hab
  refine ⟨A+B,by positivity,fun v hv y => ?_⟩
  have hpos : 0 < v := ha.trans_le hv.1
  have hZ : 0 < density ρ v y := (gaussian_density_contDiff_pos ρ hpos).2 y
  have hd := ((gaussian_density_contDiff_pos ρ hpos).1.differentiable (by norm_num) y).hasFDerivAt
  have hD := (hd.log hZ.ne').fderiv
  have hnorm := hLum v hv y
  rw [logDensityScore, LinearIsometryEquiv.norm_map, hD, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hZ.le), inv_mul_eq_div] at hnorm
  constructor
  · exact ((div_le_iff₀ hZ).1 hnorm).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+B)
        (by positivity)) hZ.le)
  · intro e he
    have hh := (hSecond v hv y e he).2.2.2.2
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : B ≤ A+B) (sq_nonneg _)) hZ.le)

open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Exact positive density of the actual joint refreshed phase,
with pointwise gradient and diagonal second derivative ratios. -/
theorem actual_phase_white_density_envelope {rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (j : ℕ) :
    let b := length (history j).1 (history j).2
    let prior := beforeNoiseLaw (phaseLaw F depth ξ history j) (baseLaw rows (depth+1) d) b
      (frozenImpulse F depth (history j).1 (history j).2)
    let ρ := prior.map (inputWhite b ξ)
    let f := density ρ 1
    (phaseLaw F depth ξ history (j+1)).map (outputWhite b ξ) =
      densityLaw volume f ∧
    ContDiff ℝ 2 f ∧ (∀ y, 0 < f y) ∧
    ∃ C > (0:ℝ), ∀ y,
      ‖fderiv ℝ f y‖ ≤ C*(1+‖y‖)*f y ∧
      (∀ e, ‖e‖ = 1 →
        |fderiv ℝ (fderiv ℝ f) y e e| ≤ C*(1+‖y‖)^2*f y) := by
  intro b prior ρ f
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) :=
    (phaseLaw_hasMoment F depth ξ history j).1
  obtain ⟨_,hF⟩ := frozenImpulse_lipschitz F depth (history j).1 (history j).2
  let : IsProbabilityMeasure prior := beforeNoiseLaw_probability _ _ b hF
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (inputWhite_measurable b ξ).aemeasurable).2 inferInstance
  have hμ := actual_phase_white_eq_unit_heat F depth hξ history j
  change (phaseLaw F depth ξ history (j+1)).map (outputWhite b ξ) = heatLaw ρ 1 at hμ
  have hPos := gaussian_density_contDiff_pos ρ (zero_lt_one : (0:ℝ) < 1)
  refine ⟨hμ.trans (heatLaw_eq_densityLaw ρ zero_lt_one),hPos.1,hPos.2,?_⟩
  obtain ⟨C,hC,h⟩ := heat_density_polynomial_spatial_ratios ρ (zero_lt_one : (0:ℝ) < 1) le_rfl
  exact ⟨C,hC,h 1 ⟨le_rfl,le_rfl⟩⟩

end
end ColdStartV13.VisitJointPhaseDensityEnvelope
#print axioms ColdStartV13.VisitJointPhaseDensityEnvelope.heat_density_polynomial_spatial_ratios
#print axioms ColdStartV13.VisitJointPhaseDensityEnvelope.actual_phase_white_density_envelope
