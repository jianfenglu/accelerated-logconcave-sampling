import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainUniformPhysicalTangent
import ColdStartV13.V0808UniformGainColumn
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw

/-! Eliminate exact dependent height casts with independently quantified
heights, not by dependent case splits on C.H. -/
namespace ColdStartV13.V0808GainStarHeightCast
open Set MeasureTheory ProbabilityTheory
open ClockScheduledRetainedColumn (Reduction)
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitStackAuxiliaryFullLabels (M)
open V0808GainUniformPhysicalTangent (uniform)
open V0808UniformGainColumn (scaledReduction)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
noncomputable section

theorem round {p m n : ℕ} (e : m=n) (ζ : Reduction p n) :
    (e ▸ (e.symm ▸ ζ : Reduction p m) : Reduction p n)=ζ := by
  cases e
  rfl

theorem uniform_eq {p m n : ℕ} (e : m=n) (ζ : Reduction p n) (θ : Icc (0:ℝ) 1) :
    uniform (e.symm ▸ ζ : Reduction p m) θ=
      (e.symm ▸ scaledReduction ζ θ : Reduction p m) := by
  cases e
  rfl

theorem observed_eq {p m h d : ℕ} (e : m=h+1)
    (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ] (ζ : Reduction p (h+1))
    (s v : ℝ) (E : State d (M p h)≃State d (M p h)) :
    observed Λ (e.symm ▸ ζ : Reduction p m) s v e E=observed Λ ζ s v rfl E := by
  cases e
  rfl

end
end ColdStartV13.V0808GainStarHeightCast
#assert_standard_axioms ColdStartV13.V0808GainStarHeightCast.round
#assert_standard_axioms ColdStartV13.V0808GainStarHeightCast.uniform_eq
#assert_standard_axioms ColdStartV13.V0808GainStarHeightCast.observed_eq
