import ColdStartV13.VisitEdropNativeInputLaw
import ColdStartV13.VisitImpulseNativeExactProjection

namespace ColdStartV13.VisitEdropNativeLawInput
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitTerminalInputProbability
open ColdStartV13.VisitTerminalUnitMoment ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitEdropOriginalPairPack ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d (M p h)

/-- Original β=1 unit tagged law, with only its native finite index cast. -/
def source (F : Frame p q L X) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ) : Measure E :=
  let H := h+1
  let nw := size p h
  let n := (paddedRows p H nw g₁ g₂).length
  let ζ : Fin n→ℝ := fun _=>1
  let eqn : n+1=M p h := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
  reindex eqn (inputLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ)

theorem probability (F : Frame p q L X) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ) :
    IsProbabilityMeasure (source (h:=h) F ξ history jstep time g₁ g₂) := by
  let H := h+1
  let nw := size p h
  let ζ : Fin (paddedRows p H nw g₁ g₂).length→ℝ := fun _=>1
  let μ := inputLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ
  let eqn := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
  change IsProbabilityMeasure (reindex eqn μ)
  exact VisitTerminalInputProbability.idx eqn μ
    (VisitTerminalInputProbability.actual F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ)

private theorem hasMoment_reindex {n m : ℕ} (e : n=m) (μ : Measure (State d n))
    (hμ : HasMoment μ) : HasMoment (reindex e μ) := by
  subst m
  exact hμ

theorem moment (F : Frame p q L X) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ) :
    HasMoment (source (h:=h) F ξ history jstep time g₁ g₂) := by
  let H := h+1
  let nw := size p h
  let ζ : Fin (paddedRows p H nw g₁ g₂).length→ℝ := fun _=>1
  let μ := inputLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ
  let eqn := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
  change HasMoment (reindex eqn μ)
  exact hasMoment_reindex eqn μ
    (VisitTerminalUnitMoment.actual F h ξ history jstep H nw time g₁ g₂
      (paths p h) (paths_inj p h) ζ)

theorem raw (F : Frame p q L X) (hp : 1≤p) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ) :
    ((phaseLaw F h ξ history (jstep+1)).prod (baseLaw p (h+1) d)).map
      (compiled g₁ g₂ : Input p (h+1) d→E)=source (h:=h) F ξ history jstep time g₁ g₂ := by
  unfold source
  exact VisitEdropNativeInputLaw.actual (h:=h) F hp ξ history jstep time g₁ g₂

end
end ColdStartV13.VisitEdropNativeLawInput
#print axioms ColdStartV13.VisitEdropNativeLawInput.probability
#print axioms ColdStartV13.VisitEdropNativeLawInput.moment
#print axioms ColdStartV13.VisitEdropNativeLawInput.raw
