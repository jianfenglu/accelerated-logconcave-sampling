import ColdStartV13.VisitPostChartWhitePull
namespace ColdStartV13.VisitPostChartObservedPhase
open MeasureTheory Set WithLp
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitJointPhaseDensityEnvelope ColdStartV13.VisitJointPhaseDensityPullback
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning
open scoped ENNReal

open ColdStartV13.VisitObservedPhaseDensityEnvelope
open ProbabilityTheory ColdStartV13.VisitPostChartWhitePull ColdStartV13.VisitPostChartWhitening
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitActualSourceScoreFourth
open ColdStartV13.ExponentialSquareMoment ColdStartV13.PolynomialMoment
noncomputable section
set_option maxHeartbeats 950000
def phaseCap (d:ℕ) (ξ:ℝ) := (diagCap ξ)^4*(4*(d:ℝ)^2*scalarGaussianFourth)
theorem actual {rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    let σ:=Real.sqrt (1-β^2)
    let P:=momentumObservedLaw (phaseLaw F depth ξ history (j+1)) β σ
    ∃g:Space d×Space d→ℝ, ContDiff ℝ 2 g ∧ (∀x,0<g x) ∧ P.map (WithLp.toLp 2)=densityLaw volume (g ∘ (@WithLp.ofLp 2 (Space d×Space d))) ∧ fourth P g≤ENNReal.ofReal (phaseCap d ξ) := by
  intro σ P
  let b := length (history j).1 (history j).2
  let η := Real.sqrt (1-β^2/(1+ξ))
  let W := observationWhiteEquiv (E:=Space d) (length_pos (history j).1 (history j).2)
    (physical_observation_variance hξ hβ hβ1).1
  let prior := beforeNoiseLaw (phaseLaw F depth ξ history j) (baseLaw rows (depth+1) d) b
    (frozenImpulse F depth (history j).1 (history j).2)
  let ρ := prior.map (latentWhite b ξ β η)


  let X:=Space d
  let D: (X×X)→L[ℝ]Joint X := W.toContinuousLinearMap.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap
  let T: (X×X)→L[ℝ]Joint X := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap.comp
    ((b⁻¹ • ContinuousLinearMap.fst ℝ X X).prod ((η⁻¹*β*(Real.sqrt (1+ξ))⁻¹) • ContinuousLinearMap.snd ℝ X X))
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) := (phaseLaw_hasMoment F depth ξ history j).1
  obtain ⟨_,hF⟩ := frozenImpulse_lipschitz F depth (history j).1 (history j).2
  let : IsProbabilityMeasure prior := beforeNoiseLaw_probability _ _ b hF
  have hM : HasMoment prior := beforeNoiseLaw_hasMoment (phaseLaw_hasMoment F depth ξ history j).2 (baseLaw_exponential _ _ _) _ hF
  have hT : Integrable T prior := integrable_of_growth hM T.continuous.measurable.aestronglyMeasurable (C:=‖T‖) 1
    (ae_of_all _ (fun x=> (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by simp) T.opNorm_nonneg)))
  have hρ : Integrable (id:Joint X→Joint X) ρ :=
    (integrable_map_measure (by fun_prop) T.continuous.measurable.aemeasurable).2 hT
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).2 inferInstance
  let c := |W.toContinuousLinearMap.det|
  obtain ⟨hd,hC,hpos,hGrow⟩ := actual_observed_phase_density_envelope F depth hξ history j hβ hβ1
  have hc : c≠0 := by
    intro h0
    have he : 0<c*density ρ 1 (W 0) := hpos 0
    simp only [h0,zero_mul,lt_self_iff_false] at he
  have hD : ‖D‖≤diagCap ξ := ContinuousLinearMap.opNorm_le_bound _ (cap_pos hξ) (fun x=>diagonal (actual_comparison_length_lower _ _) hξ hβ hβ1 x)
  have hheat : P.map D=heatLaw ρ 1 := actual_observed_phase_white_eq_heat F depth hξ history j hβ hβ1
  refine ⟨fun x=>c*density ρ 1 (D x),hC.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff,fun z=>hpos _,?_,?_⟩
  · exact hd
  · exact pull P ρ hρ D (cap_pos hξ) hD hc hheat
end
end ColdStartV13.VisitPostChartObservedPhase
#print axioms ColdStartV13.VisitPostChartObservedPhase.actual

