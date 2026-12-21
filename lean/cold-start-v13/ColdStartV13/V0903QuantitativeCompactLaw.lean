import ColdStartV13.V0903QuantitativeCompactInput
import ColdStartV13.VisitEdropNativeLawInput

/-! The sampled compact map is definitionally the physical compiled bank. -/
namespace ColdStartV13.V0903QuantitativeCompactLaw
open MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitNativeAncestralDensity VisitTerminalFullArrayPack
open ComparisonPhysicalDraws ComparisonTableTree ComparisonMomentStep ScheduledComparisonLaw
open VisitEdropOriginalPairPack VisitEdropActualNoiseLayout VisitGaussianSupply
open ExponentialSquareMoment VisitOuterArithmetic V0903QuantitativeCompactInput
noncomputable section
variable {d p h:ℕ}{q L:ℝ}

theorem pack_realized (g₁ g₂:ℝ) (z:Input p (h+1) d) :
    V0903QuantitativeCompactInput.pack (layout (p:=p) (h:=h)) (sampleLength (1/16) g₁ g₂) z =
      compiled g₁ g₂ z := rfl

theorem joint_moment (F:Frame p q L (Space d)) (n:ℕ)(ξ:ℝ)(history:ℕ→ℝ×ℝ)
    (step j:ℕ) :
    let P:=phaseLaw F n ξ history (j+1)
    let μ:=P.prod (baseLaw p (h+1) d)
    HasMoment (((baseMeasure d).prod μ).map (fun v=>
      (compiled (readScalar v.1 step 0) (readScalar v.1 step 1) v.2 : State d (M p h)))) := by
  intro P μ
  let : IsProbabilityMeasure P := (phaseLaw_hasMoment F n ξ history (j+1)).1
  have hμ : HasMoment μ := prod_hasMoment (phaseLaw_hasMoment F n ξ history (j+1)).2
    (baseLaw_exponential p (h+1) d)
  exact V0903QuantitativeCompactInput.joint (layout (p:=p) (h:=h)) step μ hμ
end
end ColdStartV13.V0903QuantitativeCompactLaw
#assert_standard_axioms ColdStartV13.V0903QuantitativeCompactLaw.pack_realized
#assert_standard_axioms ColdStartV13.V0903QuantitativeCompactLaw.joint_moment
