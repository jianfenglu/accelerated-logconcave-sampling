import ColdStartV13.VisitMeanForceUnitActiveLaw
import ColdStartV13.VisitCoefficientFreshPhysicalCenter

namespace ColdStartV13.VisitMeanForceUnitCenterLaw
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGrid ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.VisitMeanForceUnitActiveLaw (unitActive)
noncomputable section
variable {p H d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Z" => ArraySpace (Total p H) d
local notation "Y" => ArraySpace (Total p H+1) d

def centerActive (F : Frame p q L X) (i : Root p) (l : List (Clock p)) (x : X) (y : Z) : X :=
  center F x i.val l (ins y)

theorem centerActive_cont (F : Frame p q L X) (i : Root p) (l : List (Clock p)) (x : X) :
    Continuous (centerActive (H:=H) F i l x) :=
  (center_cont F x i.val l).comp ins.continuous

theorem center_read (F : Frame p q L X) (i : Root p) (l : List (Clock p)) (x : X) (y : Y) :
    centerActive F i l x (keep y)=center F x i.val l y := by
  have eq (u : Z) : keep (ins u)=u := by
    ext a
    rcases a with ⟨j,k⟩
    rw [keep_read,ins_read]
  unfold centerActive VisitCoefficientFreshPhysicalCenter.center
  rw [eq]

/-- Phase-conditional physical leaf law, not just its projection along
one score. The conditional mean force can now remove the analysis-only
precision at fixed X and length without changing any physical read. -/
theorem actual (hp : 1≤p) (ζ : Reduction p H) (μ : Measure X) [IsProbabilityMeasure μ]
    (F : Frame p q L X) (i : Root p) (l : List (Clock p)) (x : X)
    {s prec : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hprec : 10≤prec) :
    let β := gain prec
    let η := retained p H ζ s
    (rawLaw μ β (full β η)).map (center F x i.val l)=
      (unitActive μ η).map (centerActive F i l x) := by
  intro β η
  let c := centerActive (H:=H) F i l x
  have hc : Measurable c := (centerActive_cont F i l x).measurable
  have hk : Measurable (keep : Y→Z) := keep.continuous.measurable
  have h := VisitMeanForceUnitActiveLaw.physical hp ζ μ hs hprec
  change (rawLaw μ β (full β η)).map keep=unitActive μ η at h
  rw [←h,Measure.map_map hc hk]
  congr 1
  funext y
  exact (center_read F i l x y).symm

#print axioms center_read
#print axioms actual
end
end ColdStartV13.VisitMeanForceUnitCenterLaw
