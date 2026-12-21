import ColdStartV13.ComparisonEntropySchedule
import ColdStartV13.V0903QuantitativeScalarLength

/-! The averaged original scheduled pre-noise KL is exactly the sampled
finite-executable entropy. The two differences in notation are the same
law on the fresh length and the equality s/2 = (1/2)s. -/
namespace ColdStartV13.V0903QuantitativeRefreshFiniteRead
open MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning (Space)
open ComparisonTableTree (Frame)
open ComparisonEntropySchedule (preNoiseEntropy preNoiseReference_apply)
open ComparisonEndpointKernels (preNoiseKernel)
open KineticLengthHistoryLaw (lengthScalarLaw)
open VisitLengthDensity (law)
open HeatTail (heatLaw)
open scoped ENNReal
noncomputable section

theorem same {d rows : ℕ} {q L : ℝ} (F : Frame rows q L (Space d))
    (depth : ℕ) (ξ : ℝ) (π : Measure (Space d)) [IsProbabilityMeasure π]
    (j : ℕ) (k : Fin j → ℝ) (step : ℕ) :
    (∫⁻s,preNoiseEntropy F depth ξ π j (k,s) ∂lengthScalarLaw) =
      ∫⁻s,klDiv (preNoiseKernel F depth ξ j (k,s))
        ((heatLaw π (1-((1/2:ℝ)*s)^2)).prod (stdGaussian (Space d))) ∂law d step := by
  rw [V0903QuantitativeScalarLength.actual]
  apply lintegral_congr
  intro s
  rw [preNoiseEntropy,preNoiseReference_apply]
  change klDiv _ ((heatLaw π (1-(s/2)^2)).prod _) = _
  rw [show s/2=(1/2:ℝ)*s by ring]

end
end ColdStartV13.V0903QuantitativeRefreshFiniteRead
#assert_standard_axioms ColdStartV13.V0903QuantitativeRefreshFiniteRead.same
#print axioms ColdStartV13.V0903QuantitativeRefreshFiniteRead.same
