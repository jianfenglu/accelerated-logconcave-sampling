import ColdStartV13.ComparisonPhaseMeasurable
import ColdStartV13.ExactLMCMixing
import ColdStartV13.StandardAxiomAudit

/-! The canonical source Fisher value and its basic measurable interface,
without the subsequent quantitative comparison theorems. -/
namespace ColdStartV13.KineticCanonicalFisherHistory
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhaseMeasurable ColdStartV13.ExactLMCMixing
open ColdStartV13.HeatPosteriorUpper ColdStartV13.EntropyJacobian
open scoped ENNReal ProbabilityTheory MeasureTheory NNReal
noncomputable section

variable {p d : ℕ} {q L : ℝ}

def canonicalFisher (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (V : Space d→ℝ) : ∀ j : ℕ, (Fin j→ℝ)→ℝ
  | 0, _ => (gibbsFisher (quadratic 1) V (stdGaussian (Space d))).toReal
  | j+1, h => parameterFisher F n ξ j V ((fun i : Fin j => h i.castSucc),h (Fin.last j))

theorem canonicalFisher_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) (j : ℕ) :
    Measurable (canonicalFisher F n ξ V j) := by
  cases j with
  | zero => exact measurable_const
  | succ j =>
    exact (parameterFisher_measurable F n ξ j hV).comp
      ((Measurable.of_eval fun i : Fin j => measurable_pi_apply i.castSucc).prodMk
        (measurable_pi_apply (Fin.last j)))

theorem canonicalFisher_nonneg (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (V : Space d→ℝ) (j : ℕ) (a : Fin j→ℝ) : 0 ≤ canonicalFisher F n ξ V j a := by
  cases j with
  | zero => exact ENNReal.toReal_nonneg
  | succ j =>
    unfold canonicalFisher parameterFisher
    exact integral_nonneg fun x => sq_nonneg _

end
end ColdStartV13.KineticCanonicalFisherHistory

#assert_standard_axioms ColdStartV13.KineticCanonicalFisherHistory.canonicalFisher
#assert_standard_axioms ColdStartV13.KineticCanonicalFisherHistory.canonicalFisher_measurable
#assert_standard_axioms ColdStartV13.KineticCanonicalFisherHistory.canonicalFisher_nonneg
