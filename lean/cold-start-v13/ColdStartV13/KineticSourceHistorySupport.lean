import ColdStartV13.KineticLengthHistoryLaw
import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.StandardAxiomAudit

/-! The realized portion of the source prefix is already determined by
its scalar history. No selected clock-family transport is used here. -/
namespace ColdStartV13.KineticSourceHistoryParam
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.PhysicalLengthReplay ColdStartV13.RandomLengthDisintegration
open ColdStartV13.KineticSourceClockSelector
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

/-- Past histories under the original tape always lie in the exact
realized support, not just a closed containing box. -/
theorem past_scalar_supported (j : ℕ) :
    ∀ᵐ h ∂pastLaw j, ∀ i, h i ∈ Ico (1/32 : ℝ) (1/16) := by
  have he : {h : Fin j→ℝ | ∀ i, h i ∈ Ico (1/32 : ℝ) (1/16)} =
      ⋂ i : Fin j, (fun h : Fin j→ℝ => h i) ⁻¹' Ico (1/32 : ℝ) (1/16) := by
    ext h
    simp
  have hm : MeasurableSet {h : Fin j→ℝ | ∀ i, h i ∈ Ico (1/32 : ℝ) (1/16)} := by
    rw [he]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico
  exact (ae_map_iff (pastLengths_measurable j).aemeasurable hm).mpr
    (Eventually.of_forall fun h i => sampleLength_mem_Ico (h i).1 (h i).2)

theorem supported_prefix_realizes (j : ℕ) (k : Fin j→ℝ)
    (hk : ∀ i, k i∈Ico (1/32:ℝ) (1/16)) :
    ∃ h : ℕ→ℝ×ℝ, pastLengths j h = k := by
  classical
  choose w hw using fun i => exists_sampleLength_eq (hk i)
  let hist (i : ℕ) : ℝ×ℝ := if hi : i<j then w ⟨i,hi⟩ else (0,0)
  refine ⟨hist,?_⟩
  funext i
  change VisitOuterArithmetic.sampleLength (1/16) (hist i).1 (hist i).2=k i
  simpa only [hist,dite_eq_left i.isLt,Fin.eta] using hw i

end
end ColdStartV13.KineticSourceHistoryParam

#assert_standard_axioms ColdStartV13.KineticSourceHistoryParam.past_scalar_supported
#assert_standard_axioms ColdStartV13.KineticSourceHistoryParam.supported_prefix_realizes
