import ColdStartV13.VisitImpulseFixedMeanOuterL1
import ColdStartV13.VisitImpulseNativeTrueAvSource

namespace ColdStartV13.VisitImpulseNativeSampleOuterL1
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.OuterTableColumns
open scoped ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Paid joint L¹ of a physical log gives L¹ of its signed fibre means
on the original sampled Gaussian/precision product, with no fresh
scalar read or witness choice. -/
theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (f : Param d×Raw C→ℝ) (hf : Measurable f)
    (hI : Integrable f (joint C step Λ ζ)) :
    let π := bracketMeasure (C.L:ℝ)
    let K := tape C Λ ζ
    Integrable (fun z : Realization d×ℝ=>∫ x,∫ y,f (((sample step z.1,x),z.2),y)
      ∂K ((sample step z.1,x),z.2) ∂Λ.fst) ((baseMeasure d).prod π) := by
  intro π K
  let ρ := law d step
  let : IsProbabilityMeasure π := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let M := fun z : ℝ×ℝ=>∫ x,∫ y,f (((z.1,x),z.2),y) ∂K ((z.1,x),z.2) ∂Λ.fst
  have hM : Integrable M (ρ.prod π) :=
    VisitImpulseFixedMeanOuterL1.actual ρ Λ.fst π K f hf hI
  let T : Realization d×ℝ→ℝ×ℝ := Prod.map (sample step) id
  have hT : Measurable T := (sample_measurable step).prodMap measurable_id
  have hMap : ((baseMeasure d).prod π).map T=ρ.prod π := by
    unfold T
    rw [←Measure.map_prod_map _ _ (sample_measurable step) measurable_id,Measure.map_id]
    rfl
  rw [←hMap] at hM
  exact (integrable_map_measure hM.aestronglyMeasurable hT.aemeasurable).mp hM

end
end ColdStartV13.VisitImpulseNativeSampleOuterL1
#print axioms ColdStartV13.VisitImpulseNativeSampleOuterL1.actual
