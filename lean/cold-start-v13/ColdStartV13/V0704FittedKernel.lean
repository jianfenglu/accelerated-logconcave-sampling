import ColdStartV13.VisitMeanForceZeroGainFittedKernelCore
import ColdStartV13.V0704NamedRay

/-! Literal, finite fitted decoder law: first physical root followed by its
zero-labelled children, using the manuscript's original local row solve. -/
namespace ColdStartV13.V0704FittedDecoderPath
open ClockScheduledHstarPrice VisitGrid VisitController GaussianSobolev
open VisitMeanForceZeroGainFittedStep (kernel)
open MeasureTheory ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

def fittedLaw (C : Data d) (x : E) : ℕ → Measure E
  | 0 => (γ).map (fun z=>C.frame.rootSolve x z (firstRoot C.p))
  | n+1 => kernel C (firstRoot C.p) 0 (path C.p n) ∘ₘ fittedLaw C x n

theorem fitted_probability (C : Data d) (x : E) (n : ℕ) : IsProbabilityMeasure (fittedLaw C x n) := by
  induction n with
  | zero =>
    exact (Measure.isProbabilityMeasure_map_iff (rootSolve_measurable C.frame x _).aemeasurable).2 inferInstance
  | succ n ih =>
    let := ih
    change IsProbabilityMeasure (kernel C (firstRoot C.p) 0 (path C.p n) ∘ₘ fittedLaw C x n)
    infer_instance


end
end ColdStartV13.V0704FittedDecoderPath
#print axioms ColdStartV13.V0704FittedDecoderPath.fitted_probability
