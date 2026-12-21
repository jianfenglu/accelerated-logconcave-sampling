import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

namespace ColdStartV13.VisitTerminalBetaObservedCEVelocity
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {A X E : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The true old-law CE vector descends to the *same* physical
observed law, with exactly the same representative after pulling back
along the native read. A noncompact log test can therefore use its
ordinary observable velocity and true L² domain, not a putative
uniform conditional estimate. -/
theorem actual (μ : Measure A) (T : A→X) (hT : Measurable T)
    (v : A→E) (hv : MemLp v 2 μ) :
    ∃ V : X→E, StronglyMeasurable V ∧
      μ[v|(inferInstance : MeasurableSpace X).comap T]=V ∘ T ∧ MemLp V 2 (μ.map T) := by
  have hW : StronglyMeasurable[(inferInstance : MeasurableSpace X).comap T]
      (μ[v|(inferInstance : MeasurableSpace X).comap T]) := stronglyMeasurable_condExp
  obtain ⟨V,hV,hEq⟩ := hW.exists_eq_measurable_comp
  refine ⟨V,hV,hEq,?_⟩
  apply (memLp_map_measure_iff hV.aestronglyMeasurable hT.aemeasurable).2
  rw [←hEq]
  exact hv.condExp (m:=(inferInstance : MeasurableSpace X).comap T) (by norm_num)

end
end ColdStartV13.VisitTerminalBetaObservedCEVelocity
#print axioms ColdStartV13.VisitTerminalBetaObservedCEVelocity.actual
