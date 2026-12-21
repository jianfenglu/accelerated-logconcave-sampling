import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808OldBracketTransport

/-! Original scheduled old pairing is integrable on the same finite
inverse precision bracket. The pointwise price uses the original
3p times excess and the old position Fisher, not a new moment input. -/
namespace ColdStartV13.V0808OldBracketL1
open Set MeasureTheory InformationTheory ProbabilityTheory WithLp
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.V0808OldPositionFisher (prior potential)
open ColdStartV13.V0808ZeroClockProduct (oldProduct)
open ColdStartV13.V0808ZeroClockPaidL1 (excess)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "γ" => stdGaussian X

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ)
    (hKL : klDiv (phaseLaw C.frame depth ξ hist (step+1)) ((prior C).prod γ)≠⊤) :
    Integrable (mean C depth ξ hist step) (bracketMeasure C.L) := by
  let P : Measure X := prior C
  let Λ : Measure S := phaseLaw C.frame depth ξ hist (step+1)
  let k : ℝ→Joint X→ℝ := likelihood C depth ξ hist step
  let L : ℝ := (C.L:ℝ)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let : IsProbabilityMeasure P := (V0808OldPositionFisher.reference C).1
  have hL : 1≤L := by
    change (1 : ℝ) ≤ (C.L : ℝ)
    exact_mod_cast C.pars.2.2
  have hK : Measurable (Function.uncurry k) ∧
      ∀p≥10, ContDiff ℝ 2 (k p) ∧ (∀y,0<k p y) ∧
        (V0808OldBracketTransport.read Λ p).map (WithLp.toLp 2)=
          densityLaw (stdGaussian (Joint X)) (k p) :=
    V0808CanonicalOldLikelihood.actual C.frame depth hξ hist step
  have hS : ∀p≥10,ContDiff ℝ 2 (k p) ∧ (∀y,0<k p y) := fun p hp=>
    ⟨(hK.2 p hp).1,(hK.2 p hp).2.1⟩
  have hM := V0808OldBracketTransport.measured P Λ k hK.1 hS L
  let A := canonicalFisher C.frame depth ξ (potential C) (step+1) (pastLengths (step+1) hist)
  let B := max 0 (excess Λ P)
  have hRow : ∀p≥10,(∫y,‖oldProduct P (k p) (precisionGain p) y‖
      ∂V0808OldBracketTransport.read Λ p)≤A+3*p*B := by
    intro p hp
    obtain ⟨hkp,hkP,hLaw⟩ := hK.2 p hp
    exact (V0808ZeroClockPaidL1.actual C depth ξ hist step hp (k p) hkp hkP hKL hLaw).2
  change Integrable (V0808OldBracketTransport.mean P Λ k) (bracketMeasure L)
  exact V0808OldBracketTransport.integrable P Λ k hL hM A B (le_max_left _ _) hRow

end
end ColdStartV13.V0808OldBracketL1

#assert_standard_axioms ColdStartV13.V0808OldBracketL1.actual
#print axioms ColdStartV13.V0808OldBracketL1.actual
