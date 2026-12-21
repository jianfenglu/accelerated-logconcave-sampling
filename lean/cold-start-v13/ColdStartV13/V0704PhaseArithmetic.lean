import ColdStartV13.V0704LengthMixture
import ColdStartV13.ComparisonMomentStep

/-! The manuscript's two independent output Gaussians. In particular, the
normalization of the second component and the factor s/2 in the first
component are retained exactly. -/
namespace ColdStartV13.V0704PhaseArithmetic
open MeasureTheory ProbabilityTheory ComparisonMomentStep
noncomputable section

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S]

def observe (X : E) (b ξ : ℝ) (z : (E×E)×E) : E×E :=
  (X+b • (z.1.1+z.1.2),(Real.sqrt (1+ξ))⁻¹ • (z.1.1+Real.sqrt ξ • z.2))

theorem observe_measurable (X : E) (b ξ : ℝ) : Measurable (observe X b ξ) := by
  unfold observe
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem observe_eq (X : E) (b ξ : ℝ) (a z w : E) :
    observe X b ξ ((a,z),w)=physicalNoises b ξ ((X+b • a,a),z,w) := by
  simp only [observe,physicalNoises,smul_add,add_assoc]

def phaseRead (X : E) (b ξ : ℝ) (m : Measure E) : Measure (E×E) :=
  ((m.prod (stdGaussian E)).prod (stdGaussian E)).map (observe X b ξ)

theorem read_of_law (μ : Measure S) [IsProbabilityMeasure μ] {f : S→E} {m : Measure E}
    (h : HasLaw f m μ) (X : E) (b ξ : ℝ) :
    ((μ.prod (stdGaussian E)).prod (stdGaussian E)).map (fun w=>observe X b ξ ((f w.1.1,w.1.2),w.2)) =
      phaseRead X b ξ m :=
  V0704MixLaws.observable_with_two_draws μ _ h (observe X b ξ) (observe_measurable X b ξ)

end
end ColdStartV13.V0704PhaseArithmetic
#print axioms ColdStartV13.V0704PhaseArithmetic.observe_eq
#print axioms ColdStartV13.V0704PhaseArithmetic.read_of_law
