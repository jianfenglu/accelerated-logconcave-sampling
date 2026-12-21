import ColdStartV13.PhysicalLengthReplay
import ColdStartV13.KineticNextClock
import ColdStartV13.KineticReferencePair

/-! The source's frozen phase history is exactly the phase used by the
current comparison. The next and incoming transport marginals are
the ordinary heat clocks of the actual phase replay. -/
namespace ColdStartV13.KineticSourcePhaseClock
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.PhysicalLengthReplay
open ColdStartV13.KineticNextClock ColdStartV13.KineticVarianceCurrent
open ColdStartV13.KineticReferencePair ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.KineticVariance ColdStartV13.HeatLawSemigroup
noncomputable section

variable {p d : ℕ} {q L : ℝ}

def actualShiftedPhase (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (h : ℕ → ℝ×ℝ) (j : ℕ) : Measure (Phase d) :=
  beforeNoiseLaw (phaseLaw F n ξ h j) (baseLaw p (n+1) d)
    (length (h j).1 (h j).2) (frozenImpulse F n (h j).1 (h j).2)

instance actualShiftedPhase_probability (F : Frame p q L (Space d)) (n : ℕ)
    (ξ : ℝ) (h : ℕ → ℝ×ℝ) (j : ℕ) :
    IsProbabilityMeasure (actualShiftedPhase F n ξ h j) := by
  let : IsProbabilityMeasure (phaseLaw F n ξ h j) := (phaseLaw_hasMoment F n ξ h j).1
  obtain ⟨a,ha⟩ := frozenImpulse_lipschitz F n (h j).1 (h j).2
  exact beforeNoiseLaw_probability _ _ _ ha

/-- Both parts of the phase at the next index are correct, including
the actual refreshed momentum (not only the observed position). -/
theorem phaseLaw_succ_eq_refreshedPhaseLaw (F : Frame p q L (Space d)) (n : ℕ)
    (ξ : ℝ) (h : ℕ → ℝ×ℝ) (j : ℕ) :
    phaseLaw F n ξ h (j+1) =
      refreshedPhaseLaw (actualShiftedPhase F n ξ h j) (length (h j).1 (h j).2) ξ := rfl

/-- The current phase depends only on the previous *scalar* lengths. -/
theorem phaseLaw_congr_observedLengths (F : Frame p q L (Space d)) (n : ℕ)
    (ξ : ℝ) (j : ℕ) {h h' : ℕ → ℝ×ℝ}
    (hc : ∀ i<j, observedLengths h i = observedLengths h' i) :
    phaseLaw F n ξ h j = phaseLaw F n ξ h' j := by
  rw [← phaseReplayLaw_eq_frozen, ← phaseReplayLaw_eq_frozen]
  congr 1
  funext y
  exact phaseReplay_congr_history F n ξ j y hc

theorem actualShiftedPhase_undoShift (F : Frame p q L (Space d)) (n : ℕ)
    (ξ : ℝ) (h : ℕ → ℝ×ℝ) (j : ℕ) :
    (actualShiftedPhase F n ξ h j).map (undoShift (length (h j).1 (h j).2)) =
      (phaseLaw F n ξ h j).fst := by
  let μ := phaseLaw F n ξ h j
  let β := baseLaw p (n+1) d
  let b := length (h j).1 (h j).2
  let W := frozenImpulse F n (h j).1 (h j).2
  have hm : Measurable (undoShift (E:=Space d) b) := by unfold undoShift; fun_prop
  obtain ⟨_,hL⟩ := frozenImpulse_lipschitz F n (h j).1 (h j).2
  obtain ⟨_,hpre⟩ := beforeNoise_lipschitz b hL
  have hpre' : Measurable (beforeNoise b W) := hpre.continuous.measurable
  change ((μ.prod β).map (beforeNoise b W)).map (undoShift b) = μ.fst
  rw [Measure.map_map hm hpre']
  have hfun : undoShift b ∘ beforeNoise b W = (fun z : (Phase d)×NoiseBlock p (n+1) d => z.1.1) := by
    funext z
    simp only [Function.comp_apply,undoShift,beforeNoise,add_sub_cancel_right]
  rw [hfun]
  change (μ.prod β).map (Prod.fst ∘ Prod.fst) = μ.fst
  rw [← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  rfl

/-- At extra variance u, the two physical comparison marginals are the
consecutive source phase clocks. The incoming variance is u+b²; the
outgoing variance is u. Thus a selector fixed per phase history can
be consistently reused on consecutive steps. -/
theorem actual_endpoint_marginal_clocks (F : Frame p q L (Space d)) (n : ℕ)
    (ξ : ℝ) (h : ℕ → ℝ×ℝ) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    let b := length (h j).1 (h j).2
    let Λ := actualShiftedPhase F n ξ h j
    (physicalEndpointLaw Λ b u).fst = heatLaw (phaseLaw F n ξ h (j+1)).fst u ∧
    (physicalEndpointLaw Λ b u).snd = heatLaw (phaseLaw F n ξ h j).fst (u+b^2) := by
  dsimp only
  let b := length (h j).1 (h j).2
  let Λ := actualShiftedPhase F n ξ h j
  have hb : 0 ≤ b := (length_pos _ _).le
  let : IsProbabilityMeasure (Λ.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hstep : (phaseLaw F n ξ h (j+1)).fst = heatLaw Λ.fst (b^2) :=
    noisyPhase_position Λ hb ξ
  constructor
  · rw [hstep, heatLaw_add _ (sq_nonneg b) hu,physicalEndpointLaw_eq Λ hb hu]
    rw [add_comm (b^2) u]
    unfold endpointLaw Measure.fst
    have hT : Measurable (fun z : (Space d×Space d)×Space d =>
        (z.1.1 + Real.sqrt (u+b^2) • z.2,z.1.1+Real.sqrt (u+b^2) • z.2-b • z.1.2)) := by fun_prop
    rw [Measure.map_map measurable_fst hT]
    exact observe_map_heat Λ measurable_fst _
  · rw [physicalEndpointLaw_snd Λ hb hu,actualShiftedPhase_undoShift]

end
end ColdStartV13.KineticSourcePhaseClock

#print axioms ColdStartV13.KineticSourcePhaseClock.phaseLaw_succ_eq_refreshedPhaseLaw
#print axioms ColdStartV13.KineticSourcePhaseClock.phaseLaw_congr_observedLengths
#print axioms ColdStartV13.KineticSourcePhaseClock.actualShiftedPhase_undoShift
#print axioms ColdStartV13.KineticSourcePhaseClock.actual_endpoint_marginal_clocks
