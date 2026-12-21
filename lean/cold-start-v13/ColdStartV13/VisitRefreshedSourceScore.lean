import ColdStartV13.VisitRefreshedJointScore
import ColdStartV13.VisitRefreshedJointDensity

/-! Exact score on the constructed density of the literal refreshed phase. -/
namespace ColdStartV13.VisitRefreshedSourceScore
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.HeatNoiseScore ColdStartV13.HeatTail ColdStartV13.HeatEquation
open ColdStartV13.TwoNoiseScoreLaws ColdStartV13.ComparisonMomentStep
open ColdStartV13.VisitRefreshedJointScore ColdStartV13.VisitRefreshedJointDensity
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "G" => stdGaussian E

theorem actual_refreshed_source_score
    (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ) :
    let P := (ρ.prod G).map (preheatLate ξ)
    let M := momentumFibrePreparation ρ b ξ
    ∀ᵐ z ∂noisyPhase ρ b ξ, ∀ u w : E,
      fderiv ℝ (fun q => Real.log (jointRefreshedDensity ρ b ξ q)) z (u,w) =
        inner ℝ (logDensityScore (P.condKernel z.2) (b^2) z.1) u +
        inner ℝ (logDensityScore (M.condKernel z.1) (ξ/(1+ξ)) z.2) w := by
  obtain ⟨hReg, hPos, hLaw⟩ := actual_refreshed_joint_density ρ hb hξ
  exact physical_joint_tested_score ρ hb hξ (hReg.differentiable (by norm_num)) hPos hLaw

end
end ColdStartV13.VisitRefreshedSourceScore

#print axioms ColdStartV13.VisitRefreshedSourceScore.actual_refreshed_source_score
