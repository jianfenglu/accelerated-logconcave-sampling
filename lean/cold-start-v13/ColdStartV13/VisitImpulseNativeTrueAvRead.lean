import ColdStartV13.VisitImpulseNativeTrueAvSquare
import ColdStartV13.VisitImpulseLocalRawFieldBaseL2

namespace ColdStartV13.VisitImpulseNativeTrueAvRead
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitImpulseNativeTypedCovector
open ColdStartV13.VisitImpulseNativeTrueAvSource ColdStartV13.ExponentialSquareMoment
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X × X

def physicalRead (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) (z : X × Raw C) : X × B :=
  (center C.frame z.1 i.val (List.ofFn a.2) z.2, pair (nodeSlot C i a) z.2)

theorem physicalRead_lip (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) :
    ∃ L : NNReal, LipschitzWith L (physicalRead C i a) := by
  let l := List.ofFn a.2
  let p : X × Raw C →L[ℝ] X := ContinuousLinearMap.fst ℝ _ _
  let A : X × Raw C →L[ℝ] Raw C := ContinuousLinearMap.snd ℝ _ _
  let W := reads C.p C.H d
  let hk := (keep (m:=Total C.p C.H) (d:=d)).lipschitzWith.comp A.lipschitzWith
  obtain ⟨_,hC⟩ := C.frame.physicalCenter_lipschitz p.lipschitzWith
    (W.Z.lipschitzWith.comp hk) (fun k => ⟨_,(W.W k).lipschitzWith.comp hk⟩)
    (fun k => ⟨_,(W.G k).lipschitzWith.comp hk⟩) i.val l
  let R : Raw C →L[ℝ] B := VisitImpulseLocalSkewTest.pairLin (nodeSlot C i a)
  exact ⟨_,hC.prodMk (R.lipschitzWith.comp A.lipschitzWith)⟩

def render (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) (z : Param d × Raw C) : X × B :=
  physicalRead C i a (z.1.1.2,z.2)

theorem render_meas (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) :
    Measurable (render C i a) := by
  obtain ⟨_,hL⟩ := physicalRead_lip C i a
  have hQ : Measurable (fun z : Param d × Raw C => (z.1.1.2,z.2)) := by fun_prop
  exact hL.continuous.measurable.comp hQ

/-- The original random centre and physical W/G read are jointly L²
on the actual finite sampled Av source, not a hypothetical phase. -/
theorem actual (C : Data d) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (step : ℕ) (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H) :
    MemLp (render C i a) 2 (joint C step Λ ζ) := by
  let M := joint C step Λ ζ
  let Q : Param d × Raw C → X × Raw C := fun z => (z.1.1.2,z.2)
  have hQ : Measurable Q := by unfold Q; fun_prop
  have hRaw : MemLp Q 2 M := VisitImpulseNativeTrueAvSquare.raw_pair C step Λ hΛ ζ
  have hMap : MemLp (id : X × Raw C → X × Raw C) 2 (M.map Q) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hQ.aemeasurable).mpr hRaw
  obtain ⟨_,hL⟩ := physicalRead_lip C i a
  have hL₂ : MemLp (physicalRead C i a) 2 (M.map Q) :=
    VisitImpulseLocalRawFieldBaseL2.lip_memLp (physicalRead C i a) hL hMap
  exact hL₂.comp_of_map hQ.aemeasurable

end
end ColdStartV13.VisitImpulseNativeTrueAvRead
#print axioms ColdStartV13.VisitImpulseNativeTrueAvRead.render_meas
#print axioms ColdStartV13.VisitImpulseNativeTrueAvRead.actual
