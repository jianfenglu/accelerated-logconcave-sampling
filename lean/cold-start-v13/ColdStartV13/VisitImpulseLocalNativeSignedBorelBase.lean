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

theorem center_joint (C:Data d) (i:Root C.p) (a:Prefix C.p C.H) :
    Continuous (fun s:E×Tape C=>center C.frame s.1 i.val (List.ofFn a.2) s.2) :=by
  let R:=reads C.p C.H d
  let B: E×Tape C→L[ℝ]Retained C.p C.H d:=keep.comp (ContinuousLinearMap.snd ℝ E (Tape C))
  have hX:LipschitzWith 1 (Prod.fst:E×Tape C→E):=LipschitzWith.prod_fst
  obtain ⟨_,h⟩:=C.frame.physicalCenter_lipschitz hX
    (R.Z.lipschitzWith.comp B.lipschitzWith)
    (fun k=>⟨_,(R.W k).lipschitzWith.comp B.lipschitzWith⟩)
    (fun k=>⟨_,(R.G k).lipschitzWith.comp B.lipschitzWith⟩) i.val (List.ofFn a.2)
  exact h.continuous

theorem score_joint {T:Type*} [MeasurableSpace T] {m:ℕ}
    (K:Kernel T E) [IsMarkovKernel K] (g β:T→ℝ)
    (hg:Measurable g) (hb:Measurable β) (hβ:∀t,(β t)^2<1)
    (e:T→Fin m→ℝ) (he:∀j,Measurable (fun t=>e t j)) :
    Measurable (fun q:T×ArraySpace m d=>
      g q.1 • z (K q.1) (β q.1) (normalizedRead (β q.1) (e q.1) q.2)) :=by
  have hR:=read_joint (d:=d) β hb e he
  have hz:=z_joint K β hb hβ
  have hG:Measurable (fun q:T×ArraySpace m d=>g q.1):=hg.comp measurable_fst
  exact hG.smul (hz.comp (measurable_fst.prodMk hR))

end
end ColdStartV13.VisitImpulseLocalNativeSignedBorel
#print axioms ColdStartV13.VisitImpulseLocalNativeSignedBorel.center_joint
#print axioms ColdStartV13.VisitImpulseLocalNativeSignedBorel.score_joint
