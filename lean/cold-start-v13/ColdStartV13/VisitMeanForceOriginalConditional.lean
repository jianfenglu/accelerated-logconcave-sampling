import ColdStartV13.VisitMeanForceOriginalLeafLaw
import ColdStartV13.VisitMeanForceUnitCenterMoments
import ColdStartV13.VisitMeanForcePhysicalPaidLeaf

namespace ColdStartV13.VisitMeanForceOriginalConditional
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitMeanForcePhysicalImpulse
open ColdStartV13.VisitMeanForcePressureGeometry (rootOf)
open ColdStartV13.VisitMeanForceUnitCenterLaw (centerActive centerActive_cont)
open ColdStartV13.VisitMeanForceUnitActiveLaw (unitActive)
open ColdStartV13.VisitMeanForceOriginalPairColumn (ones)
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open scoped ENNReal
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => NoiseBlock p (h+1) d

def conditionalInput (μ : Measure X) (x : X) : Measure (Input p (h+1) d) :=
  (μ.prod (baseLaw p (h+1) d)).map (fun z : X×A=>((x,z.1),z.2))

/-- The conditional comparison impulse's normalized momentum loss
has exactly the weighted native unit leaf mean. This is the same
conditional physical input given X, with the two original independent
Gaussian arrays and original P law, not a law with the pressure bound
as a definition. -/
theorem actual (F : Frame p q L X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : X) {S : ℝ} (hS : S≠0) :
    (∫ z:Input p (h+1) d,(S/2)⁻¹ • (z.1.2-impulseAtLength F h S z)
      ∂conditionalInput (p:=p) (h:=h) μ x) =
      ∑ i : Index p h,weight i •
        (∫ y,F.force (leafRadius q i) (centerActive F (rootOf i) (entry i).1.2 x y)
          ∂unitActive μ (retained p (h+1) (ones p (h+1)) S)) := by
  let η := retained p (h+1) (ones p (h+1)) S
  let R := conditionalInput (p:=p) (h:=h) μ x
  let M := fun z : X×A=>((x,z.1),z.2)
  have hM : Measurable M := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hLaw (i : Index p h) : R.map (leafCenter F h S i)=
      (unitActive μ η).map (centerActive F (rootOf i) (entry i).1.2 x) := by
    change ((μ.prod (baseLaw p (h+1) d)).map M).map (leafCenter F h S i)=_
    rw [Measure.map_map (leafCenter_continuous F h S i).measurable hM]
    exact VisitMeanForceOriginalLeafLaw.actual F i x S μ
  have hLip (i : Index p h) : LipschitzWith F.lip (F.force (leafRadius q i)) := by
    change LipschitzWith F.lip (F.force (radius q (rootOf i).val (entry i).1.2))
    exact F.force_lip (radius_bounds F.q_pos F.q_ceil _ _).1
      (radius_bounds F.q_pos F.q_ceil _ _).2
  have hInt (i : Index p h) :
      Integrable (F.force (leafRadius q i)) (R.map (leafCenter F h S i)) := by
    rw [hLaw i]
    apply (integrable_map_measure (hLip i).continuous.measurable.aestronglyMeasurable
      (centerActive_cont F (rootOf i) (entry i).1.2 x).measurable.aemeasurable).2
    exact VisitMeanForceUnitCenterMoments.actual μ hμ η F (rootOf i) (entry i).1.2 x _ (hLip i)
  change (∫ z:Input p (h+1) d,(S/2)⁻¹ • (z.1.2-impulseAtLength F h S z) ∂R)=_
  rw [conditional F h hS R hInt]
  apply Finset.sum_congr rfl
  intro i _
  rw [hLaw i,integral_map
    (centerActive_cont F (rootOf i) (entry i).1.2 x).measurable.aemeasurable
    (hLip i).continuous.measurable.aestronglyMeasurable]

#print axioms actual
end
end ColdStartV13.VisitMeanForceOriginalConditional
