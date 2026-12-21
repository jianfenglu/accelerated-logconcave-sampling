import ColdStartV13.VisitObservedPhaseWhite
import ColdStartV13.VisitJointPhaseDensityPullback

/-! Positive C² density of the actual observed finite-comparison phase
in native joint position and noisy momentum coordinates. The explicit
Jacobian uses the source step length and combined physical observation
variance, including full precision. -/
namespace ColdStartV13.VisitObservedPhaseDensityEnvelope
open MeasureTheory Set WithLp
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitJointPhaseDensityEnvelope ColdStartV13.VisitJointPhaseDensityPullback
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning
open scoped ENNReal
set_option maxHeartbeats 1500000

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def observationWhiteEquiv {b η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    Joint E ≃L[ℝ] Joint E :=
  let U := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  let X : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft
    (Units.mk0 b⁻¹ (inv_ne_zero hb.ne'))
  let V : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft
    (Units.mk0 η⁻¹ (inv_ne_zero hη.ne'))
  U.trans ((X.prodCongr V).trans U.symm)

theorem observationWhiteEquiv_apply {b η : ℝ} (hb : 0 < b) (hη : 0 < η) (z : E×E) :
    observationWhiteEquiv hb hη (WithLp.toLp 2 z) = observedWhite b η z := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Actual (X,V_β) score growth for every Gaussian observation
precision in the source range. Interpretation: positive joint density
with respect to the ordinary ℓ² volume and linear spatial gradient
ratio. No density assertion about subsequent A′ is included. -/
theorem actual_observed_phase_density_envelope {rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    let b := length (history j).1 (history j).2
    let σ := Real.sqrt (1-β^2)
    let η := Real.sqrt (1-β^2/(1+ξ))
    let W := observationWhiteEquiv (E:=Space d) (length_pos (history j).1 (history j).2)
      (physical_observation_variance hξ hβ hβ1).1
    let prior := beforeNoiseLaw (phaseLaw F depth ξ history j) (baseLaw rows (depth+1) d) b
      (frozenImpulse F depth (history j).1 (history j).2)
    let ρ := prior.map (latentWhite b ξ β η)
    let f := fun x => |W.toContinuousLinearMap.det| * density ρ 1 (W x)
    (momentumObservedLaw (phaseLaw F depth ξ history (j+1)) β σ).map (WithLp.toLp 2) =
      densityLaw volume f ∧
    ContDiff ℝ 2 f ∧ (∀ y, 0 < f y) ∧
    ∃ C > (0:ℝ), ∀ y, ‖fderiv ℝ f y‖ ≤ C*(1+‖y‖)*f y := by
  intro b σ η W prior ρ f
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) :=
    (phaseLaw_hasMoment F depth ξ history j).1
  obtain ⟨_,hF⟩ := frozenImpulse_lipschitz F depth (history j).1 (history j).2
  let : IsProbabilityMeasure prior := beforeNoiseLaw_probability _ _ b hF
  have hm : Measurable (latentWhite (E:=Space d) b ξ β η) :=
    (WithLp.measurable_toLp _ _).comp (by fun_prop)
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    inferInstance
  have hμ := actual_observed_phase_white_eq_heat F depth hξ history j hβ hβ1
  change (momentumObservedLaw (phaseLaw F depth ξ history (j+1)) β σ).map
    (observedWhite b η) = heatLaw ρ 1 at hμ
  have hDiff := (gaussian_density_contDiff_pos ρ (zero_lt_one : (0:ℝ)<1)).1
  have hPos := (gaussian_density_contDiff_pos ρ (zero_lt_one : (0:ℝ)<1)).2
  obtain ⟨C,hC,hRatio⟩ := heat_density_polynomial_spatial_ratios ρ (zero_lt_one : (0:ℝ)<1)
    le_rfl
  have hPull : (densityLaw volume f).map W = densityLaw volume (density ρ 1) :=
    map_continuous_linear_density volume W _ hDiff.continuous (fun y => (hPos y).le)
  have hEq : ((momentumObservedLaw (phaseLaw F depth ξ history (j+1)) β σ).map
    (WithLp.toLp 2)).map W = (densityLaw volume f).map W := by
    rw [Measure.map_map W.continuous.measurable (WithLp.measurable_toLp _ _)]
    exact hμ.trans ((heatLaw_eq_densityLaw ρ zero_lt_one).trans hPull.symm)
  refine ⟨continuous_linear_map_cancel W _ _ hEq,?_,?_,?_⟩
  · exact contDiff_const.mul (hDiff.comp W.toContinuousLinearMap.contDiff)
  · intro y
    have hdet : W.toContinuousLinearMap.det ≠ 0 := by
      change LinearMap.det W.toLinearEquiv.toLinearMap ≠ 0
      have hh : (↑W.toLinearEquiv.det : ℝ) ≠ 0 := (W.toLinearEquiv.det).ne_zero
      simpa only [LinearEquiv.coe_det] using hh
    exact mul_pos (abs_pos.mpr hdet) (hPos _)
  · have hh := pullback_density_gradient_ratio W (density ρ 1) (hDiff.of_le (by norm_num))
      (fun x => (hPos x).le) hC.le (fun x => (hRatio 1 ⟨le_rfl,le_rfl⟩ x).1)
    let B := C*‖W.toContinuousLinearMap‖*(1+‖W.toContinuousLinearMap‖)
    refine ⟨B+1,by dsimp [B]; positivity,fun y => (hh y).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith)
      (by positivity)) (mul_nonneg (abs_nonneg _) (hPos _).le)

end
end ColdStartV13.VisitObservedPhaseDensityEnvelope
#print axioms ColdStartV13.VisitObservedPhaseDensityEnvelope.actual_observed_phase_density_envelope
