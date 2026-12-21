import ColdStartV13.RandomLengthDisintegration
import ColdStartV13.KernelEntropyMeasurable
import ColdStartV13.KineticCanonicalFisherHistoryCore
import ColdStartV13.StandardAxiomAudit

/-! The exact source observables on the retained physical history, before
the quantitative length-fibre contraction and transport-clock estimates. -/
namespace ColdStartV13.KineticActualHistoryAveraging
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.RandomLengthDisintegration ColdStartV13.KineticCanonicalFisherHistory
open ColdStartV13.GibbsCurvature ColdStartV13.KernelEntropyMeasurable
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

def sourcePhaseEntropy (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (ρ : Measure (Space d)) (h : Fin j→ℝ) : ℝ≥0∞ :=
  klDiv (pastKernel F n ξ j h) (ρ.prod (stdGaussian (Space d)))

def sourcePositionEntropy (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (ρ : Measure (Space d)) (h : Fin j→ℝ) : ℝ :=
  (klDiv ((pastKernel F n ξ j h).fst) ρ).toReal

def sourceMomentumEntropy (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (ρ : Measure (Space d)) (h : Fin j→ℝ) : ℝ :=
  (sourcePhaseEntropy F n ξ j ρ h).toReal-sourcePositionEntropy F n ξ j ρ h

theorem sourcePhaseEntropy_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (ρ : Measure (Space d)) [IsProbabilityMeasure ρ] :
    Measurable (sourcePhaseEntropy F n ξ j ρ) := by
  exact kernelKL_measurable (pastKernel F n ξ j)
    (Kernel.const (Fin j→ℝ) (ρ.prod (stdGaussian (Space d))))

theorem sourcePositionEntropy_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (ρ : Measure (Space d)) [IsProbabilityMeasure ρ] :
    Measurable (sourcePositionEntropy F n ξ j ρ) := by
  exact (kernelKL_measurable (pastKernel F n ξ j).fst
    (Kernel.const (Fin j→ℝ) ρ)).ennreal_toReal

theorem sourceMomentumEntropy_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (ρ : Measure (Space d)) [IsProbabilityMeasure ρ] :
    Measurable (sourceMomentumEntropy F n ξ j ρ) :=
  (sourcePhaseEntropy_measurable F n ξ j ρ).ennreal_toReal.sub
    (sourcePositionEntropy_measurable F n ξ j ρ)

def sourceRegularizer (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (V : Space d→ℝ)
    (ell : ℝ) (j : ℕ) (h : Fin j→ℝ) : ℝ :=
  ell^2/128*canonicalFisher F n ξ V j h+ξ*sourceMomentumEntropy F n ξ j (gibbs V) h

end
end ColdStartV13.KineticActualHistoryAveraging

#assert_standard_axioms ColdStartV13.KineticActualHistoryAveraging.sourcePhaseEntropy
#assert_standard_axioms ColdStartV13.KineticActualHistoryAveraging.sourcePositionEntropy
#assert_standard_axioms ColdStartV13.KineticActualHistoryAveraging.sourceMomentumEntropy
#assert_standard_axioms ColdStartV13.KineticActualHistoryAveraging.sourcePhaseEntropy_measurable
#assert_standard_axioms ColdStartV13.KineticActualHistoryAveraging.sourcePositionEntropy_measurable
#assert_standard_axioms ColdStartV13.KineticActualHistoryAveraging.sourceMomentumEntropy_measurable
#assert_standard_axioms ColdStartV13.KineticActualHistoryAveraging.sourceRegularizer
