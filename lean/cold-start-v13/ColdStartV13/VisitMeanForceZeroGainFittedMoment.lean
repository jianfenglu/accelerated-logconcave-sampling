import ColdStartV13.VisitMeanForceZeroGainRawMarginal
import ColdStartV13.VisitCoefficientFreshPhysicalCenter
import ColdStartV13.VisitFreshAutomaticRMS

namespace ColdStartV13.VisitMeanForceZeroGainFittedMoment
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientFreshPhysicalCenter
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- The actual fitted center law at every path has the finite second
moment needed for quadratic duality. At zero gain no moment assumption
on the replaced phase-side read is needed: it was placed exclusively
in the original spare and then removed by the same native keep. -/
theorem actual (C : Data d) (μ : Measure E) [IsProbabilityMeasure μ] (ζ : Reduction C.p C.H)
    {β : ℝ} (hβ : 0<β) (i : Clock C.p) (l : List (Clock C.p)) (x : E) :
    let J := axis (d:=d) β (full β (retained C.p C.H ζ 0))
    let law := (sourceRetainedJoint μ J β).fst
    MemLp (id : E→E) 2 (law.map (center C.frame x i l)) := by
  intro J law
  let Y := ArraySpace (Total C.p C.H) d
  let readsA := reads C.p C.H d
  let F := fun a:Y=>(inputs C.frame readsA i l (x,a)).1
  have hC : center C.frame x i l=F ∘ keep := rfl
  obtain ⟨_,hL⟩ := Frame.physicalCenter_lipschitz (D:=Y) C.frame
    (X:=fun _=>x) (LipschitzWith.const x) readsA.Z.lipschitzWith
    (fun w=>⟨_,(readsA.W w).lipschitzWith⟩)
    (fun w=>⟨_,(readsA.G w).lipschitzWith⟩) i l
  have hLip : LipschitzWith _ F := hL
  have hM : Measurable F := hLip.continuous.measurable
  have hKeep : Measurable (keep : ArraySpace (Total C.p C.H+1) d→Y) := keep.continuous.measurable
  have hRaw : law.map keep=stdGaussian Y := VisitMeanForceZeroGainRawMarginal.actual μ ζ hβ
  rw [hC,←Measure.map_map hM hKeep,hRaw]
  exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable hM.aemeasurable).mpr
    (VisitFreshAutomaticRMS.of_lip (stdGaussian Y) F hLip)
end
end ColdStartV13.VisitMeanForceZeroGainFittedMoment
#print axioms ColdStartV13.VisitMeanForceZeroGainFittedMoment.actual
