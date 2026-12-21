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

theorem current_cont (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    Continuous (fun q:(E×Z)×E=>velocity C q.1.1 hr hr1 q.1.2-
      skewScore C hr hr1 q.1.1 q.1.2 q.2) :=by
  let F:E×E→(E→L[ℝ]E):=fun x=>matV C x.1 hr hr1 x.2
  let XW:(E×Z)×E→E×E:=fun q=>(q.1.1,q.1.2.1)
  let M:(E×Z)×E→(E→L[ℝ]E):=F ∘ XW
  have hProj:Continuous XW:=continuous_fst.fst.prodMk continuous_fst.snd.fst
  have hF:Continuous F:=(VisitImpulseJointMatrix.smooth C hr hr1).continuous
  have hM:Continuous M:=hF.comp hProj
  have hArg:Continuous (Prod.snd:(E×Z)×E→E):=continuous_snd
  have hCorr:Continuous (fun q:(E×Z)×E=>skewScore C hr hr1 q.1.1 q.1.2 q.2):=by
    change Continuous (fun q:(E×Z)×E=>((1/2:ℝ) • (M q) q.2,(0:E)))
    exact ((hM.clm_apply hArg).const_smul (1/2:ℝ)).prodMk continuous_const
  have hVg:Continuous (fun q:(E×Z)×E=>velocity C q.1.1 hr hr1 q.1.2):=
    (VisitImpulseLocalRawFieldL2.canonical_cont C hr hr1).comp continuous_fst
  exact hVg.sub hCorr

end
end ColdStartV13.VisitImpulseLocalNativeSignedBorel
#print axioms ColdStartV13.VisitImpulseLocalNativeSignedBorel.current_cont
