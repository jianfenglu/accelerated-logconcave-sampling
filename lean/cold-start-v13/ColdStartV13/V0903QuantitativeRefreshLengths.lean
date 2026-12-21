import ColdStartV13.KineticLengthHistoryLaw
import ColdStartV13.KineticSourceClockSelectorCore

/-! Appending the actual independent fresh scalar keeps the original history unchanged.
These are the raw length observations; no transport selector or slope kernel is used. -/
namespace ColdStartV13.V0903QuantitativeRefreshLengths
open Set Filter MeasureTheory ProbabilityTheory
open PhysicalLengthReplay RandomLengthDisintegration VisitOuterArithmetic
open KineticLengthHistoryLaw KineticSourceClockSelector
noncomputable section

theorem next_prefix (j : ℕ) (h : ℕ→ℝ×ℝ) :
    appendScalar j (pastLengths j h, observedLengths h j) = pastLengths (j+1) h := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [appendScalar,pastLengths]
  | cast i => simp [appendScalar,pastLengths]

theorem fresh_scalar_supported : ∀ᵐ s ∂lengthScalarLaw, s ∈ Ico (1/32 : ℝ) (1/16) := by
  have hm : Measurable (fun z : ℝ×ℝ => sampleLength (1/16) z.1 z.2) := by unfold sampleLength; fun_prop
  exact (ae_map_iff hm.aemeasurable measurableSet_Ico).mpr
    (Eventually.of_forall fun z => sampleLength_mem_Ico z.1 z.2)

/-- Every point on the genuine scalar support can be inserted as the
fresh length without changing any prior scalar history. No measurable
selection of realizing Gaussian pairs is needed. -/
theorem exists_realized_fresh_scalar (j : ℕ) (h : ℕ→ℝ×ℝ) {s : ℝ}
    (hs : s ∈ Ico (1/32 : ℝ) (1/16)) :
    ∃ h' : ℕ→ℝ×ℝ, pastLengths j h' = pastLengths j h ∧ observedLengths h' j = s := by
  classical
  obtain ⟨g,hg⟩ := exists_sampleLength_eq hs
  let h' := Function.update h j g
  refine ⟨h',?_,?_⟩
  · funext i
    change sampleLength (1/16) (h' i).1 (h' i).2 = sampleLength (1/16) (h i).1 (h i).2
    rw [show h' i = h i from Function.update_of_ne (ne_of_lt i.isLt) g h]
  · change sampleLength (1/16) (h' j).1 (h' j).2 = s
    rw [show h' j = g from Function.update_self j g h]
    exact hg

end
end ColdStartV13.V0903QuantitativeRefreshLengths
#assert_standard_axioms ColdStartV13.V0903QuantitativeRefreshLengths.next_prefix
#assert_standard_axioms ColdStartV13.V0903QuantitativeRefreshLengths.exists_realized_fresh_scalar
#assert_standard_axioms ColdStartV13.V0903QuantitativeRefreshLengths.fresh_scalar_supported
