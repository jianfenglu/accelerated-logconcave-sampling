import ColdStartV13.VisitDriverTape
import ColdStartV13.VisitArrayConditioning
import ColdStartV13.StandardAxiomAudit
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The literal coordinate gradient and original output distribution,
independently of any terminal approximation theorem. -/
namespace ColdStartV13.VisitScheduledActualOutput
open MeasureTheory WithLp
open ColdStartV13.VisitDriverTape ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitScheduledDriver
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open scoped ProbabilityTheory MeasureTheory
noncomputable section

variable {d : ℕ} [Nontrivial (Space d)]

def originalGradientCoords (U : Space d→ℝ) (x : Vec d) : Vec d :=
  (gradient U (toLp 2 x)).ofLp

def actualOutput (U : Space d→ℝ) (p₀ : Space d) (L₀ : ℝ)
    (A : ℕ) (ε κ : ℝ) : Measure (Space d) :=
  (baseMeasure d).map (fun ω =>
    toLp 2 ((scheduledRun A ε κ L₀ p₀.ofLp (originalGradientCoords U) (source ω)).value.1))

end
end ColdStartV13.VisitScheduledActualOutput

#assert_standard_axioms ColdStartV13.VisitScheduledActualOutput.originalGradientCoords
#assert_standard_axioms ColdStartV13.VisitScheduledActualOutput.actualOutput
