import ColdStartV13.ScheduledComparisonLaw
import ColdStartV13.ComparisonPositionTail

/-! The manuscript's actual scheduled position marginal satisfies the
numerator regularity in Eqs. (shifted-plane) and (gap-heat). -/
namespace ColdStartV13.ScheduledDensityTail
open MeasureTheory ProbabilityTheory
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonPositionTail ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitArrayConditioning ColdStartV13.GibbsCurvature
open ColdStartV13.SourceShiftedPlane ColdStartV13.EntropyJacobian
noncomputable section
variable {p d : ℕ} {q L : ℝ}

theorem phaseLaw_position_tail (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) :
    ∃ U : Space d → ℝ, ContDiff ℝ 1 U ∧ Integrable (fun x => Real.exp (-U x)) volume ∧
      gibbs U = (phaseLaw F depth ξ history j).map Prod.fst ∧ DensityTail (normalizedDensity U) :=
  gaussianPhaseIterate_source_tail _ _ _ _ (fun _ => inferInstance)
    (fun _ => baseLaw_exponential _ _ _)
    (fun i => frozenImpulse_lipschitz F depth (history i).1 (history i).2)
    (fun i => length_pos (history i).1 (history i).2) j

end
end ColdStartV13.ScheduledDensityTail
