import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.ComparisonEndpointKernels
import ColdStartV13.KineticSourcePhaseClock
import ColdStartV13.StandardAxiomAudit

/-! A fresh supported length is realizable without changing the old phase.
The retained pre-noise kernel is exactly the shifted phase of the realizing
history, including the current half-length. No measurable selection needed. -/
namespace ColdStartV13.V0903QuantitativeHistoryRealize
open MeasureTheory Set
open VisitArrayConditioning (Space)
open ComparisonTableTree (Frame)
open VisitOuterArithmetic (sampleLength)
open RandomLengthDisintegration (pastLengths)
open KineticSourcePhaseClock (actualShiftedPhase phaseLaw_congr_observedLengths)
open PhysicalLengthReplay (observedLengths)
open ScheduledComparisonLaw (phaseLaw length)
open ComparisonEndpointKernels (preNoiseKernel preNoiseKernel_apply_realized)
noncomputable section
theorem actual {p d:ℕ}{q L:ℝ}(F:Frame p q L (Space d))(n:ℕ)(ξ:ℝ)(hist:ℕ→ℝ×ℝ)(j:ℕ)
    {s:ℝ}(hs:s∈Ico (1/32:ℝ) (1/16)):
    ∃h:ℕ→ℝ×ℝ, phaseLaw F n ξ h j=phaseLaw F n ξ hist j ∧
      sampleLength (1/16) (h j).1 (h j).2=s ∧
      length (h j).1 (h j).2=s/2 ∧
      preNoiseKernel F n ξ j (pastLengths j hist,s)=actualShiftedPhase F n ξ h j:=by
  classical
  obtain ⟨z,hz⟩:=KineticSourceClockSelector.exists_sampleLength_eq hs
  let h:=Function.update hist j z
  have eq:pastLengths j h=pastLengths j hist:=by
    funext i
    change sampleLength (1/16) (h i).1 (h i).2=_
    rw [show h i=hist i from Function.update_of_ne (ne_of_lt i.isLt) z hist]
    rfl
  have cur:observedLengths h j=s:=by
    change sampleLength (1/16) (h j).1 (h j).2=_
    rw [show h j=z from Function.update_self j z hist];exact hz
  refine ⟨h,phaseLaw_congr_observedLengths F n ξ j (fun i lt=>congrFun eq ⟨i,lt⟩),cur,?_,?_⟩
  · change (1/2:ℝ)*observedLengths h j=s/2
    rw [cur];ring
  · rw [←eq,←cur]
    exact preNoiseKernel_apply_realized F n ξ j h
end
end ColdStartV13.V0903QuantitativeHistoryRealize
#assert_standard_axioms ColdStartV13.V0903QuantitativeHistoryRealize.actual
