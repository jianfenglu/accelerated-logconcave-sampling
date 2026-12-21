import ColdStartV13.VisitImpulseLocalClockIntegrandForm
import ColdStartV13.VisitImpulseLocalRawFieldL2

/-! The actual jointly measurable Ω signed integrand at coefficient one.
The unconstrained measurable parametrization clamps only outside the
original length/precision supports; all selected evaluations agree literally. -/
namespace ColdStartV13.VisitImpulseLocalClockNativeParameters
open Set Finset MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulseLocalSkewTest ColdStartV13.VisitImpulseLocalClockIntegrandForm
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def test (C:Data d) (i:Root C.p) (a:Prefix C.p C.H)
    (μ:Measure E) (x:E) (ζ:Reduction C.p C.H) (s p t:ℝ) (y:Tape C):ℝ :=
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  let β:=gain p
  let e:=full β (retained C.p C.H ζ s)
  let W:=VisitImpulseFullArrayPair.pair (d:=d) j y
  let X:=center C.frame x i.val l y
  let S:=(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
  let J:=velocity C X hr.1 hr.2 W-skewScore C hr.1 hr.2 X W S
  inner ℝ S (raw C hr.1 hr.2 X t W J)

def signed (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) (s:ℝ) (x:E) (p t:ℝ):ℝ :=
  let μ:=Λ.condKernel x
  let β:=gain p
  let e:=full β (retained C.p C.H ζ s)
  ∫ y,test C i a μ x ζ s p t y ∂(sourceRetainedJoint μ (axis β e) β).fst

def deltaSq (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) (s:ℝ) (x:E) (p t:ℝ):ℝ≥0∞ :=
  let μ:=Λ.condKernel x
  let β:=gain p
  let e:=full β (retained C.p C.H ζ s)
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  ∫⁻y,ENNReal.ofReal (‖
    let W:=VisitImpulseFullArrayPair.pair (d:=d) j y
    let X:=center C.frame x i.val l y
    let S:=(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
    let J:=velocity C X hr.1 hr.2 W-skewScore C hr.1 hr.2 X W S
    VisitImpulseLocalLeadingClock.delta C hr.1 hr.2 X false t W J‖^2) ∂
    (sourceRetainedJoint μ (axis β e) β).fst

def residualSq (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) (s:ℝ) (x:E) (p t:ℝ):ℝ≥0∞ :=
  let μ:=Λ.condKernel x
  let β:=gain p
  let e:=full β (retained C.p C.H ζ s)
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  ∫⁻y,ENNReal.ofReal (‖ColdStartV13.LocalResidualNodes.localResidual C.frame hr.1 hr.2 t
      (center C.frame x i.val l y,VisitImpulseFullArrayPair.pair (d:=d) j y)‖^2) ∂
    (sourceRetainedJoint μ (axis β e) β).fst


end
end ColdStartV13.VisitImpulseLocalClockNativeParameters
