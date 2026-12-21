import ColdStartV13.V0704ComparisonPhase
import ColdStartV13.KineticSourceClockSelectorCore

/-! The scalar pointwise comparison covers every attainable length, including
the lower endpoint. This merely changes the length representation; it is
not an almost-everywhere conclusion from mixing. -/
namespace ColdStartV13.V0704FullLengthFibre
open MeasureTheory ProbabilityTheory VisitArrayConditioning VisitOuterArithmetic
open ComparisonPhysicalDraws ComparisonTableTree ScheduledComparisonLaw VisitIdealDriverStep
open TVTransfer V0704PhaseArithmetic V0704ComparisonPhase
noncomputable section
variable {p d : ℕ} {q L : ℝ}
local notation "E" => Space d

theorem of_seed_fibres (F : Frame p q L E) (n : ℕ) (ξ : ℝ) (w : E×E)
    (A : Kernel ℝ (E×E)) {c : ℝ}
    (h : ∀ u v : ℝ,
      let s := sampleLength (1/16) u v
      eventTV (A s) (phaseRead w.1 (s/2) ξ ((baseLaw p (n+1) d).map
        (fun z=>frozenImpulse F n u v (w,z))))≤c) :
    ∀ s∈Set.Ico (1/32:ℝ) (1/16),eventTV (A s) (fixedStep F n ξ s w)≤c := by
  intro s hs
  obtain ⟨z,hz⟩ := KineticSourceClockSelector.exists_sampleLength_eq hs
  have H := h z.1 z.2
  dsimp only at H
  rw [fixedStepAtSeeds F n ξ w,hz] at H
  exact H

end
end ColdStartV13.V0704FullLengthFibre
#print axioms ColdStartV13.V0704FullLengthFibre.of_seed_fibres
