import ColdStartV13.VisitComplementDensity
namespace ColdStartV13.VisitRawFullDensity
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]

theorem fixed_ambient_density (h : X×E→ℝ) (hs : ContDiff ℝ 2 h) (hp : ∀ z, 0 < h z) :
    let g := fun z : X×E => pairDensity stdDensity z * h z
    densityLaw ((stdGaussian X).prod (stdGaussian E)) h =
      densityLaw ((volume : Measure X).prod (volume : Measure E)) g ∧
      ContDiff ℝ 2 g ∧ (∀ z,0 < g z) := by
  intro g
  let f := pairDensity (E:=E) (stdDensity (E:=X))
  have hF : ContDiff ℝ 2 f := pairDensity_contDiff _ stdDensity_contDiff
  have hP : ∀ z, 0 < f z := fun z => mul_pos (stdDensity_pos z.1) (stdDensity_pos z.2)
  have hG : (stdGaussian X).prod (stdGaussian E) =
      densityLaw ((volume : Measure X).prod (volume : Measure E)) f := by
    calc
      (stdGaussian X).prod (stdGaussian E) = (densityLaw volume (stdDensity (E:=X))).prod (stdGaussian E) :=
        congrArg (fun m : Measure X => m.prod (stdGaussian E)) stdGaussian_eq_densityLaw
      _ = _ := densityLaw_prod_stdGaussian _ stdDensity_contDiff.continuous.measurable (fun z => (stdDensity_pos z).le)
  refine ⟨?_,hF.mul hs,fun z => mul_pos (hP z) (hp z)⟩
  rw [hG]
  unfold densityLaw
  rw [← withDensity_mul _ hF.continuous.measurable.ennreal_ofReal hs.continuous.measurable.ennreal_ofReal]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (hP z).le).symm
end
end ColdStartV13.VisitRawFullDensity
#print axioms ColdStartV13.VisitRawFullDensity.fixed_ambient_density