import ColdStartV13.VisitCanonicalSharpPair
import ColdStartV13.VisitSharpMomentum
import ColdStartV13.StandardAxiomAudit

/-! Canonical score correction on the very same retained history used by
the contraction theorem. The momentum side uses the original observation
kernel and an absolute bracket price. The actual projected positional
score is left to its analytic identification theorem. -/
namespace ColdStartV13.VisitSharpHistory
open MeasureTheory ProbabilityTheory InformationTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.KineticActualHistoryAveraging ColdStartV13.KineticCanonicalFisherHistory
open ColdStartV13.GibbsCurvature
open ColdStartV13.VisitSharpObservationKernel
open scoped ENNReal
noncomputable section

variable {d p : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => (X × X)

/-- Measurability and the two sharp-functional comparisons needed at the
canonical original time. Kinetic entropy and canonical position Fisher
use the original Gibbs target and the same retained history. -/
theorem comparisons (F : Frame p q L X) (n : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {V : X → ℝ} (hV : ContDiff ℝ 1 V) [IsProbabilityMeasure (gibbs V)]
    {L₀ : ℝ} (hL : 1 ≤ L₀) {α : ℝ} (hα : α^2*(33:ℝ) ≤ 1/262144)
    (u : ∀ j : ℕ, (Fin j → ℝ) × (ℝ × S) → X)
    (hu : ∀ j, Measurable (u j))
    (hFin : ∀ j h, (∀ i : Fin j, h i ∈ Ico (1/32:ℝ) (1/16)) →
      sourcePhaseEntropy F n ξ j (gibbs V) h ≠ ⊤)
    (hU : ∀ j h, (∀ i : Fin j, h i ∈ Ico (1/32:ℝ) (1/16)) →
      MemLp (fun w => u j (h,w)) 2 (bracketLaw F n ξ L₀ j h) ∧
      (∫ w, ‖u j (h,w)‖^2 ∂bracketLaw F n ξ L₀ j h) ≤ canonicalFisher F n ξ V j h) :
    let H := VisitCanonicalSharpPair.sharp F n ξ V α (bracketLaw F n ξ L₀)
      u (VisitSharpMomentum.mark F n ξ)
    (∀ j, Measurable (H j)) ∧
    ∀ j h, (∀ i : Fin j, h i ∈ Ico (1/32:ℝ) (1/16)) →
      let hx := sourcePositionEntropy F n ξ j (gibbs V) h
      let k := sourceMomentumEntropy F n ξ j (gibbs V) h
      let r := sourceRegularizer F n ξ V (1/32) j h
      (k+r)/4 ≤ H j h-hx ∧ H j h-hx ≤ 2*(k+r) := by
  intro H
  let : ∀ j, IsMarkovKernel (bracketLaw F n ξ L₀ j) :=
    bracketLaw_markov F n ξ L₀ hL
  refine ⟨fun j => VisitCanonicalSharpPair.sharp_measurable F n ξ hV α
    (bracketLaw F n ξ L₀) u (VisitSharpMomentum.mark F n ξ) hu
      (VisitSharpMomentum.mark_measurable F n ξ) j,?_⟩
  intro j h hs hx k r
  have hF := hFin j h hs
  obtain ⟨hUM,hUP⟩ := hU j h hs
  obtain ⟨hZM,hZP⟩ := VisitSharpMomentum.bracket_energy F n ξ L₀ hL j h (gibbs V) hF
  exact VisitCanonicalSharpPair.sharp_comparisons F n hξ V hα (bracketLaw F n ξ L₀)
    u (VisitSharpMomentum.mark F n ξ) j h hF hUM hZM hUP hZP

end
end ColdStartV13.VisitSharpHistory

#assert_standard_axioms ColdStartV13.VisitPrecisionFirstMoment.bracket
#assert_standard_axioms ColdStartV13.VisitSharpMomentum.bracket_energy
#assert_standard_axioms ColdStartV13.VisitSharpHistory.comparisons
