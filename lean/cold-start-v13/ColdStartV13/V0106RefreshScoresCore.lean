import ColdStartV13.V0808RetainedFisherRealization
import ColdStartV13.VisitEdropInitialConditionalMarks
import ColdStartV13.StandardAxiomAudit

/-! The physical signed endpoint itself, independent of its later
refresh and retained-history comparison theorems. -/
namespace ColdStartV13.V0106RefreshScores
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open VisitArrayConditioning VisitObservedPhaseWhite ComparisonMomentStep
open VisitSparePhysical VisitEdropInitialConditionalMarks
open scoped ENNReal Gradient RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

def observed (P : Measure S) (β : ℝ) := momentumObservedLaw P β (√(1-β^2))

instance observed_prob (P : Measure S) [IsProbabilityMeasure P] (β : ℝ) :
    IsProbabilityMeasure (observed P β) :=
  (Measure.isProbabilityMeasure_map_iff
    (show Measurable (observeMomentum (E:=X) β (√(1-β^2))) from by unfold observeMomentum; fun_prop).aemeasurable).2
    inferInstance

/-- At the physical half-log refresh clock both marks and the coupled
observation transform together, so precisely one gain factor remains. -/
def physical (P : Measure S) [IsProbabilityMeasure P] (b ξ p : ℝ) (V : X→ℝ) : ℝ :=
  let Λ := noisyPhase P b ξ
  let : IsProbabilityMeasure Λ := noisyPhase_probability P b ξ
  ∫z, ⟪V0808RetainedFisherRealization.mark P b ξ p V z,sourceZ Λ p z⟫ ∂observed Λ (precisionGain p)

end
end ColdStartV13.V0106RefreshScores
#assert_standard_axioms ColdStartV13.V0106RefreshScores.physical
