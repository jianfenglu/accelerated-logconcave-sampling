import ColdStartV13.VisitActualCanonicalPhaseLikelihood
import ColdStartV13.VisitGainScoreEnvelope
namespace ColdStartV13.VisitCanonicalPhaseJets
open Set Filter MeasureTheory ProbabilityTheory WithLp InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitActualCanonicalPhaseLikelihood ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical ColdStartV13.VisitGainScoreEnvelope
open ColdStartV13.HeatEquation ColdStartV13.HeatSpatialJets ColdStartV13.FisherHeatPointwise
noncomputable section
set_option maxHeartbeats 1050000

theorem standard_smooth {d : ℕ} (m : ℕ) : ContDiff ℝ (m:WithTop ℕ∞) (stdDensity (E:=Joint (Space d))) := by
  unfold stdDensity
  have hr : ContDiff ℝ (m:WithTop ℕ∞) (fun y : Joint (Space d)=>‖y‖^2) := by
    simp_rw [←real_inner_self_eq_norm_sq]
    exact ContDiff.inner ℝ contDiff_id contDiff_id
  exact contDiff_const.mul ((hr.neg.div_const 2).exp)

theorem smooth {d : ℕ} (P : Measure (Space d×Space d)) [IsProbabilityMeasure P]
    {b ξ p : ℝ} (hb : 0<b) (hη : 0<noise ξ p) (m : ℕ) :
    ContDiff ℝ (m:WithTop ℕ∞) (canonical P b ξ p) ∧ ∀ y,0<canonical P b ξ p y := by
  let W := observationWhiteEquiv (E:=Space d) hb hη
  let ρ := P.map (latentWhite b ξ (precisionGain p) (noise ξ p))
  have hMap : Measurable (latentWhite (E:=Space d) b ξ (precisionGain p) (noise ξ p)) :=
    (WithLp.measurable_toLp _ _).comp (by fun_prop)
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hMap.aemeasurable).2 inferInstance
  rw [canonical_eq P hb hη]
  have hN : ∀ y,0<density ρ 1 y := (gaussian_density_contDiff_pos ρ zero_lt_one).2
  have hdet : W.toContinuousLinearMap.det ≠ 0 := by
    change LinearMap.det W.toLinearEquiv.toLinearMap ≠ 0
    simpa only [LinearEquiv.coe_det] using (W.toLinearEquiv.det : ℝˣ).ne_zero
  refine ⟨?_,fun y=>div_pos (mul_pos (abs_pos.mpr hdet) (hN _)) (stdDensity_pos y)⟩
  exact (contDiff_const.mul ((gaussian_density_contDiff_nat ρ zero_lt_one m).comp W.toContinuousLinearMap.contDiff)).div
    (standard_smooth m) (fun y=>(stdDensity_pos y).ne')

theorem log_smooth {d : ℕ} (P : Measure (Space d×Space d)) [IsProbabilityMeasure P]
    {b ξ p : ℝ} (hb : 0<b) (hη : 0<noise ξ p) (m : ℕ) :
    ContDiff ℝ (m:WithTop ℕ∞) (fun y=>Real.log (canonical P b ξ p y)) :=
  (smooth P hb hη m).1.log (fun y=>((smooth P hb hη m).2 y).ne')
end
end ColdStartV13.VisitCanonicalPhaseJets
#print axioms ColdStartV13.VisitCanonicalPhaseJets.log_smooth
