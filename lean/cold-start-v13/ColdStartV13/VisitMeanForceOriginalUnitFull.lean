import ColdStartV13.VisitMeanForceOriginalPairColumn
import ColdStartV13.VisitMeanForceUnitActiveLaw

namespace ColdStartV13.VisitMeanForceOriginalUnitFull
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitRankOneGaussian ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.VisitMeanForceOriginalPairLayout ColdStartV13.VisitMeanForceOriginalPairProjection
open ColdStartV13.VisitMeanForceOriginalPairColumn
open ColdStartV13.VisitMeanForceUnitActiveLaw (unitActive)
noncomputable section
variable {p H d m : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p H+1) d
local notation "A" => NoiseBlock p H d

def fullUnit (μ : Measure X) (η : Fin m→ℝ) : Measure (ArraySpace (m+1) d) :=
  (μ.prod (stdGaussian (ArraySpace (m+1) d))).map
    (fun z=>replaceProjection (axis 1 (full 1 η)) z.1 z.2)

/-- Prior to projecting out the spare, the packed old physical pair
has exactly the same β=1 law as the genuine full unit momentum
replacement, with the same original P law on the same base variables. -/
theorem actual (μ : Measure X) [IsProbabilityMeasure μ] (S : ℝ) :
    (μ.prod (baseLaw p H d)).map (fun z : X×A=>
      packPair (replaceProjection (lift (directionAtLength p H S)) z.1 z.2.1,z.2.2))=
        fullUnit μ (retained p H (ones p H) S) := by
  let η := retained p H (ones p H) S
  let Q := axis (d:=d) 1 (full 1 η)
  let e := directionAtLength p H S
  let T : X×A→X×Y := Prod.map id packPair
  let B := fun z:X×Y=>replaceProjection Q z.1 z.2
  let R := fun z:X×A=>packPair (replaceProjection (lift e) z.1 z.2.1,z.2.2)
  have hT : Measurable T := measurable_id.prodMap packPair_measurable
  have hB : Measurable B := by unfold B replaceProjection;fun_prop
  have hQ : Q=lift (full 1 η) := by unfold Q axis; simp only [div_one]
  have hEq : R=B ∘ T := by
    funext z
    have h := VisitMeanForceOriginalPairProjection.actual layout leftEmb layout_left outside_left e z.1 z.2
    change R z=replaceProjection (lift (column layout e)) z.1 (packPair z.2) at h
    rw [VisitMeanForceOriginalPairColumn.actual p H S] at h
    change R z=replaceProjection Q z.1 (packPair z.2)
    rw [hQ]
    exact h
  have hNoise : (μ.prod (baseLaw p H d)).map T=μ.prod (stdGaussian Y) := by
    unfold T
    rw [←Measure.map_prod_map _ _ measurable_id packPair_measurable,Measure.map_id,packPair_standard]
  change (μ.prod (baseLaw p H d)).map R=(μ.prod (stdGaussian Y)).map B
  rw [hEq,←Measure.map_map hB hT,hNoise]

theorem keep_law (μ : Measure X) (η : Fin m→ℝ) :
    (fullUnit μ η).map keep=unitActive μ η := by
  unfold fullUnit unitActive
  rw [Measure.map_map keep.continuous.measurable (by unfold replaceProjection;fun_prop)]
  rfl

/-- Any genuine finite set of distinct physical tagged Gaussian rows
whose standard push is already proved gives the identical unit law.
The spare is still present; this is not only equality of the pressure
test or equality after an arbitrary projected variable. -/
theorem tagged {Ω : Type*} [MeasurableSpace Ω] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (r : Ω→ArraySpace (m+1) d)
    (hr : Measurable r) (hStd : ν.map r=stdGaussian (ArraySpace (m+1) d)) (η : Fin m→ℝ) :
    (μ.prod ν).map (fun z=>replaceProjection (axis 1 (full 1 η)) z.1 (r z.2))=fullUnit μ η := by
  let V := Prod.map (id : X→X) r
  let B := fun z:X×ArraySpace (m+1) d=>replaceProjection (axis 1 (full 1 η)) z.1 z.2
  have hv : Measurable V := measurable_id.prodMap hr
  have hb : Measurable B := by unfold B replaceProjection;fun_prop
  change (μ.prod ν).map (B ∘ V)=(μ.prod (stdGaussian (ArraySpace (m+1) d))).map B
  rw [←Measure.map_map hb hv]
  unfold V
  rw [←Measure.map_prod_map _ _ measurable_id hr,Measure.map_id,hStd]

#print axioms actual
#print axioms keep_law
#print axioms tagged
end
end ColdStartV13.VisitMeanForceOriginalUnitFull
