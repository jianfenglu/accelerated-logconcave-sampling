import ColdStartV13.VisitComplementDensity

namespace ColdStartV13.VisitTerminalBetaFlatFreshLaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity stdDensity_contDiff
  stdGaussian_eq_densityLaw)
open scoped ENNReal
noncomputable section

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Adjoin the original independent Gaussian to the same old Haar
density, keeping the two native flat factors with no conditional
comap in the ambient product-measure instance. -/
theorem actual (m : Measure X) (f : X→ℝ) (hf : Measurable f) (hp : ∀x,0≤f x) :
    (densityLaw m f).prod (stdGaussian E)=
      densityLaw (m.prod (volume : Measure E)) (pairDensity f) := by
  rw [stdGaussian_eq_densityLaw]
  unfold densityLaw
  rw [prod_withDensity hf.ennreal_ofReal
    stdDensity_contDiff.continuous.measurable.ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ (fun z : X×E=>?_))
  exact (ENNReal.ofReal_mul (hp z.1)).symm

end
end ColdStartV13.VisitTerminalBetaFlatFreshLaw
#print axioms ColdStartV13.VisitTerminalBetaFlatFreshLaw.actual
