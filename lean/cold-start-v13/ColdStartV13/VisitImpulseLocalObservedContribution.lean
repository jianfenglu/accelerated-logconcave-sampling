import ColdStartV13.VisitImpulseLocalLeadingClock
import ColdStartV13.VisitImpulseLocalSkewTest
import ColdStartV13.VisitImpulseNativeDeltaColumn
import ColdStartV13.VisitImpulseLocalSelectedBudget
import ColdStartV13.VisitCoefficientJointHessianPrice

open Set Finset MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitImpulseNativeDeltaColumn ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitImpulseLocalLeadingClock
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

namespace ColdStartV13.VisitImpulseLocalClockOmegaFinal
def contribution (C:Data d) (Λ:Measure ((V (Fin d))×(V (Fin d)))) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s:ℝ) (x:(V (Fin d))) (p:ℝ):ℝ≥0∞ :=
  let μ:=Λ.condKernel x
  let β:=gain p
  let e:=full β (retained C.p C.H ζ s)
  let law:=(sourceRetainedJoint μ (axis β e) β).fst
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  let W:=VisitImpulseFullArrayPair.pair (d:=d) j
  let X:=center C.frame x i.val l
  let S:=fun y=>(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
  let J:=fun y=>velocity C (X y) hr.1 hr.2 (W y)-skewScore C hr.1 hr.2 (X y) (W y) (S y)
  ENNReal.ofReal |∫y,inner ℝ (S y) (∫t in (0:ℝ)..1,delta C hr.1 hr.2 (X y) true t (W y) (J y)) ∂law|

end ColdStartV13.VisitImpulseLocalClockOmegaFinal

namespace ColdStartV13.VisitImpulseLocalClockContributionBorel
def signedRead (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s:ℝ) (x:E) (p:ℝ):ℝ :=
  let μ:=Λ.condKernel x
  let β:=gain p
  let e:=full β (retained C.p C.H ζ s)
  let law:=(sourceRetainedJoint μ (axis β e) β).fst
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  let W:=VisitImpulseFullArrayPair.pair (d:=d) j
  let X:=center C.frame x i.val l
  let S:=fun y=>(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
  let J:=fun y=>velocity C (X y) hr.1 hr.2 (W y)-skewScore C hr.1 hr.2 (X y) (W y) (S y)
  ∫y,inner ℝ (S y) (∫t in (0:ℝ)..1,delta C hr.1 hr.2 (X y) true t (W y) (J y)) ∂law

end ColdStartV13.VisitImpulseLocalClockContributionBorel

namespace ColdStartV13.VisitImpulseLocalClockJointSelection
open ColdStartV13.VisitImpulseLocalClockContributionBorel ColdStartV13.VisitImpulseLocalClockSelectedSum
def selectedSigned (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (ζ:Reduction C.p C.H) (s:ℝ) (x:E) (p:ℝ):ℝ :=
  ∑j:Selected C,signedRead C Λ j.1 j.2 ζ s x p

end ColdStartV13.VisitImpulseLocalClockJointSelection
end
#print axioms ColdStartV13.VisitImpulseLocalClockOmegaFinal.contribution
#print axioms ColdStartV13.VisitImpulseLocalClockContributionBorel.signedRead
#print axioms ColdStartV13.VisitImpulseLocalClockJointSelection.selectedSigned
