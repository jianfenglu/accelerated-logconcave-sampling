import ColdStartV13.VisitMeanForceOriginalPairCenter
import ColdStartV13.VisitMeanForceOriginalUnitFull
import ColdStartV13.VisitMeanForceUnitCenterLaw
import ColdStartV13.VisitMeanForcePressureGeometry

namespace ColdStartV13.VisitMeanForceOriginalLeafLaw
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.VisitMeanForcePhysicalImpulse
open ColdStartV13.VisitMeanForcePressureGeometry (rootOf path_length)
open ColdStartV13.VisitMeanForceUnitCenterLaw (centerActive centerActive_cont)
open ColdStartV13.VisitMeanForceUnitActiveLaw (unitActive)
open ColdStartV13.VisitMeanForceOriginalPairLayout
open ColdStartV13.VisitMeanForceOriginalPairColumn (ones)
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitRankOneGaussian
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.ScheduledComparisonLaw
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d
local notation "Z" => ArraySpace (Total p (h+1)) d
local notation "A" => NoiseBlock p (h+1) d

/-- The fitted center read of the original Gaussian pair at physical
length S has precisely the conditional unit native law already used
to remove the auxiliary precision. This is a full measure equality
at arbitrary fixed X; no inequality is used to identify the mean. -/
theorem actual (F : Frame p q L X) (i : Index p h) (x : X) (S : ℝ)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    let k := rootOf i
    let l := (entry i).1.2
    (((μ.prod (baseLaw p (h+1) d)).map (fun z : X×A=>
      leafCenter F h S i ((x,z.1),z.2))))=
       (unitActive μ (retained p (h+1) (ones p (h+1)) S)).map (centerActive F k l x) := by
  intro k l
  let η := retained p (h+1) (ones p (h+1)) S
  let e := directionAtLength p (h+1) S
  let c := centerActive (H:=h+1) F k l x
  let P := fun z : X×A=>packPair (replaceProjection (lift e) z.1 z.2.1,z.2.2)
  let R := fun z : X×A=>leafCenter F h S i ((x,z.1),z.2)
  have hc : Measurable c := (centerActive_cont F k l x).measurable
  have hk : Measurable (keep : Y→Z) := keep.continuous.measurable
  have hP : Measurable P := by unfold P replaceProjection; exact packPair_measurable.comp (by fun_prop)
  have hL : l.length≤h := (path_length i).le
  have hLiteral : R=(c ∘ keep) ∘ P := by
    funext z
    have hC := VisitMeanForceOriginalPairCenter.actual F k l hL x
      (replaceProjection (lift e) z.1 z.2.1,z.2.2)
    change leafCenter F h S i ((x,z.1),z.2)=centerActive F k l x (keep (P z))
    rw [VisitMeanForceUnitCenterLaw.center_read F k l x (P z)]
    exact hC.symm
  have hRaw : (μ.prod (baseLaw p (h+1) d)).map P=VisitMeanForceOriginalUnitFull.fullUnit μ η :=
    VisitMeanForceOriginalUnitFull.actual μ S
  change (μ.prod (baseLaw p (h+1) d)).map R=(unitActive μ η).map c
  rw [hLiteral,←Measure.map_map (hc.comp hk) hP,hRaw,←Measure.map_map hc hk,
    VisitMeanForceOriginalUnitFull.keep_law]

#print axioms actual
end
end ColdStartV13.VisitMeanForceOriginalLeafLaw
