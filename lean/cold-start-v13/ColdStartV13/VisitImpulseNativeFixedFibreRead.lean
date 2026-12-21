import ColdStartV13.VisitImpulseNativeTypedCovector
import ColdStartV13.VisitImpulseLocalRawFieldBaseL2
import ColdStartV13.VisitImpulseLocalRawMoments

namespace ColdStartV13.VisitImpulseNativeFixedFibreRead
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseFullArrayPair
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X×(X×X)

def render (C : Data d) (x : X) (i : Root C.p) (a : Prefix C.p C.H) : Raw C → Z :=
  fun y=>(center C.frame x i.val (List.ofFn a.2) y,pair (nodeSlot C i a) y)

theorem lip (C : Data d) (x : X) (i : Root C.p) (a : Prefix C.p C.H) :
    ∃ K : NNReal,LipschitzWith K (render C x i a) := by
  obtain ⟨_,h⟩ := VisitImpulseLocalRawFieldBaseL2.center_lip C x i.val (List.ofFn a.2)
  let A := VisitImpulseLocalSkewTest.pairLin (d:=d) (nodeSlot C i a)
  exact ⟨_,h.prodMk A.lipschitzWith⟩

theorem actual (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ]
    (hKL : klDiv μ (stdGaussian X) ≠ ⊤) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s w : ℝ) :
    let P := law C μ ζ s w
    IsProbabilityMeasure P ∧ Measurable (render C x i a) ∧ MemLp (render C x i a) 2 P := by
  intro P
  let β := gain w
  let e := full β (retained C.p C.H ζ s)
  have hP : IsProbabilityMeasure P := VisitImpulseLocalRawMoments.probability μ β e
  let : IsProbabilityMeasure P := hP
  have h₂ : MemLp (id : Raw C → Raw C) 2 P := VisitImpulseLocalRawMoments.array_second μ β e hKL
  obtain ⟨_,h⟩ := lip C x i a
  exact ⟨hP,h.continuous.measurable,VisitImpulseLocalRawFieldBaseL2.lip_memLp _ h h₂⟩

end
end ColdStartV13.VisitImpulseNativeFixedFibreRead
#print axioms ColdStartV13.VisitImpulseNativeFixedFibreRead.actual
