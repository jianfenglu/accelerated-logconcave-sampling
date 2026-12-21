import ColdStartV13.VisitDensityRatioCalculus
import ColdStartV13.VisitObservedPhaseTwoSided
import ColdStartV13.VisitActualRawGaussianBounds
namespace ColdStartV13.VisitObservedPhaseSecond
open MeasureTheory Set WithLp
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitObservedPhaseDensityEnvelope ColdStartV13.VisitObservedGaussianLower
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
open ColdStartV13.HeatDensitySourceTail ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning
open scoped ENNReal NNReal
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitObservedPhaseTwoSided
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_observed_second_ratio {rows d : ℕ} {q L : ℝ}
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
    RatioTwo f := by
  intro b σ η W prior ρ f
  have HH := actual_observed_two_sided F depth hξ history j hβ hβ1
  refine ⟨HH.1,?_⟩
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) :=
    (phaseLaw_hasMoment F depth ξ history j).1
  obtain ⟨_,hImp⟩ := frozenImpulse_lipschitz F depth (history j).1 (history j).2
  let : IsProbabilityMeasure prior := beforeNoiseLaw_probability _ _ b hImp
  have hm : Measurable (latentWhite (E:=Space d) b ξ β η) :=
    (WithLp.measurable_toLp _ _).comp (by fun_prop)
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hn : W.toContinuousLinearMap.det ≠ 0 := by
    change LinearMap.det W.toLinearEquiv.toLinearMap ≠ 0
    simpa only [LinearEquiv.coe_det] using (W.toLinearEquiv.det).ne_zero
  exact (RatioTwo.const _ (abs_pos.mpr hn)).prod
    ((heat_ratio_two ρ (v:=1) (by norm_num)).comp_linear W.toContinuousLinearMap)

#print axioms actual_observed_second_ratio
end
end ColdStartV13.VisitObservedPhaseSecond
