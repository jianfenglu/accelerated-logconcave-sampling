import ColdStartV13.V0903ChartUniqueness
import ColdStartV13.VisitTerminalOriginalNoisyRealization

namespace ColdStartV13.V0903SelectedChart
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitTerminalFullArrayPack VisitTerminalAllLabels VisitTerminalAllNodeTape
open VisitNativeTraceRead VisitSparePhysical VisitEdropNativeImpulseMap
open ComparisonTableTree ComparisonPhysicalDraws VisitTerminalRealizeInput
open VisitContinuousReadoutGrowth VisitLocalActualRayEnvelope VisitTerminalAllVisitChart
open InitialBlockJacobian InitialBlockCoordinates
open VisitEdropActualNoiseColumn
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => State d (M p h)

/-- The checkpoint-selected chart is the physical sampler chart for every
current length pair simultaneously. Choosing it does not replace it by a
different chart at each sampled length. -/
theorem selected (D : ClockScheduledHstarPrice.Data d) :
    let h := D.H-1
    ∃ C : State d (M D.p h)≃State d (M D.p h), ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      ∀g₁ g₂,(C:_→_)=chartMap D.frame g₁ g₂ := by
  intro h
  obtain ⟨_,allData⟩ := VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨_,_,C,⟨E,hC,_⟩,cC,iC,_,_,_,hRead,_⟩ := allData D
  exact ⟨C,cC,iC,fun g₁ g₂=>actual D.frame D.p1 g₁ g₂ C E hC (hRead g₁ g₂)⟩

end
end ColdStartV13.V0903SelectedChart
#print axioms ColdStartV13.V0903SelectedChart.actual
