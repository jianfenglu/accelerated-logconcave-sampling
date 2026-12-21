import ColdStartV13.VisitImpulseNativeLagL2
import ColdStartV13.VisitImpulseNativeLogScoreL2

namespace ColdStartV13.VisitImpulseNativeTypedCovector
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeLagBill
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

abbrev Raw (C : Data d) := ArraySpace (Total C.p C.H+1) d
abbrev Cov (d : ℕ) := (Space d × Space d) →L[ℝ] ℝ

/-- The exact original same-tape conditional law, with finite precision. -/
def law (C : Data d) (μ : Measure X) (ζ : Reduction C.p C.H) (s w : ℝ) : Measure (Raw C) :=
  let β := gain w
  let e := full β (retained C.p C.H ζ s)
  (sourceRetainedJoint μ (axis β e) β).fst

def input (C : Data d) (μ : Measure X) (ζ : Reduction C.p C.H) (s w : ℝ)
    (j : Fin (size C.p C.H)) : Raw C → Cov d :=
  let β := gain w
  pA μ β (full β (retained C.p C.H ζ s)) j

def lag (C : Data d) (u : C.ClockChoice) (μ : Measure X) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s w : ℝ) : Raw C → Cov d :=
  let l := List.ofFn a.2
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j := nodeSlot C i a
  fun y => hhatCLM (fun z => phi0 C.frame hr.1 hr.2 (u i a) (center C.frame x i.val l y,z))
    (input C μ ζ s w j y) (pair j y)

/-- A separate typed projection of the original physical input score.
The gain and both finite tape indices are pinned before the projection. -/
theorem input_L2 (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ]
    (hKL : klDiv μ (stdGaussian X) ≠ ⊤) (ζ : Reduction C.p C.H)
    {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/16)) (hw : 10 ≤ w) (j : Fin (size C.p C.H)) :
    MemLp (input C μ ζ s w j) 2 (law C μ ζ s w) := by
  have h := VisitImpulseNativeLogScoreL2.actual (d:=d) (p:=C.p) (H:=C.H)
    μ hKL C.p1 ζ (s:=s) (w:=w) hs hw
  exact h.2 j

/-- A separate typed projection of the same physical lag, from the
original paid coefficient row. No added condition on μ or hhat. -/
theorem lag_L2 (C : Data d) (u : C.ClockChoice) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s w : ℝ} (hw : 10 ≤ w)
    (hFin : VisitCoefficientLocalEndpoint.energy C u i a false .lag Λ ζ 1 s x w ≠ ⊤) :
    MemLp (lag C u (Λ.condKernel x) x i a ζ s w) 2 (law C (Λ.condKernel x) ζ s w) := by
  have h := VisitImpulseNativeLagL2.actual C u Λ x i a ζ (s:=s) (p:=w) hw hFin
  exact h.2

end
end ColdStartV13.VisitImpulseNativeTypedCovector
#print axioms ColdStartV13.VisitImpulseNativeTypedCovector.input_L2
#print axioms ColdStartV13.VisitImpulseNativeTypedCovector.lag_L2
