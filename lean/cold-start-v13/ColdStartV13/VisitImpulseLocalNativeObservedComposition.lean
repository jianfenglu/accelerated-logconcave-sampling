import ColdStartV13.VisitImpulseLocalNativeSignedBorelBase
import ColdStartV13.VisitImpulseLocalNativeCurrentBorel
import ColdStartV13.VisitImpulseSignedObservableBorel
import ColdStartV13.VisitImpulseLocalClockIntegrandForm
import ColdStartV13.VisitImpulseLocalRawFieldL2

/-! Joint Borel regularity of the true signed local integrand on varying
length/history/precision and the unchanged full source tape. No fresh-G
model is inserted, and the derivative of the output is the physical one. -/
namespace ColdStartV13.VisitImpulseLocalNativeSignedBorel
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitImpulseNativeDeltaColumn ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitTerminalBorelSource ColdStartV13.VisitTerminalBorelJets
open ColdStartV13.VisitImpulseLocalClockIntegrandForm
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem observed_meas {A:Type*} [MeasurableSpace A] (C:Data d)
    {r:ℝ} (hr:0<r) (hr1:r≤1)
    (X:A→ℝ×(E×Z)) (hX:Measurable X) (V:A→Z) (hV:Measurable V) (S:A→E) (hS:Measurable S):
    Measurable (fun q=>inner ℝ (S q) (raw C hr hr1 (X q).2.1 (X q).1 (X q).2.2 (V q))) ∧
    Measurable (fun q=>VisitImpulseLocalLeadingClock.delta C hr hr1
      (X q).2.1 false (X q).1 (X q).2.2 (V q)) ∧
    Measurable (fun q=>ColdStartV13.LocalResidualNodes.localResidual C.frame hr hr1 (X q).1 (X q).2) :=by
  let B:A→(ℝ×(E×Z))×Z:=fun q=>(X q,V q)
  have hB:Measurable B:=hX.prodMk hV
  let F:(ℝ×(E×Z))×Z→E:=fun b=>raw C hr hr1 b.1.2.1 b.1.1 b.1.2.2 b.2
  have hF:Continuous F:=VisitImpulseLocalClockIntegrandForm.continuous C hr hr1
  let I:E×E→ℝ:=fun b=>inner ℝ b.1 b.2
  have hI:Continuous I:=continuous_inner
  let R:ℝ×(E×Z)→E:=fun b=>ColdStartV13.LocalResidualNodes.localResidual C.frame hr hr1 b.1 b.2
  let D:(ℝ×(E×Z))×Z→E:=fun b=>VisitImpulseLocalLeadingClock.delta C hr hr1 b.1.2.1 false b.1.1 b.1.2.2 b.2
  obtain ⟨hR,_,hD⟩:=VisitImpulseLocalClockRawFields.actual C hr hr1
  have hR₀:Continuous R:=hR
  have hD₀:Continuous D:=hD
  have hf:Measurable (F ∘ B):=hF.measurable.comp hB
  constructor
  · change Measurable (I ∘ fun q=>(S q,F (B q)))
    exact hI.measurable.comp (hS.prodMk hf)
  · constructor
    · change Measurable (D ∘ B)
      exact hD₀.measurable.comp hB
    · change Measurable (R ∘ X)
      exact hR₀.measurable.comp hX


end
end ColdStartV13.VisitImpulseLocalNativeSignedBorel
#print axioms ColdStartV13.VisitImpulseLocalNativeSignedBorel.observed_meas
