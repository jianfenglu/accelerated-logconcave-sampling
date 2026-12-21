import ColdStartV13.VisitTerminalUnitTaggedDensity
import ColdStartV13.VisitMovingGainMoment
namespace ColdStartV13.VisitTerminalUnitMoment
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.ComparisonMomentStep ColdStartV13.ExponentialSquareMoment
noncomputable section
set_option maxHeartbeats 1000000
/-- The unattenuated full padded array has an exponential-square moment. No estimates at
finite p, ratio-of-likelihood assumption or implicit limiting argument enters. -/
theorem actual {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hi : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) :
    HasMoment (inputLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ) := by
  let n := (paddedRows grid H nw g₁ g₂).length+1
  let X := Space d
  let E := ArraySpace n d
  let μ := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let tags := actualMixedTags H time g₁ g₂ paths
  let U := taggedArray (d:=d) tags
  let Q := lift (d:=d) (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
  let old := ContinuousLinearMap.fst ℝ (X×X) E
  let P := (ContinuousLinearMap.snd ℝ X X).comp old
  let B := (remainder Q).comp (ContinuousLinearMap.snd ℝ (X×X) E)+Q.comp P
  let R := ((ContinuousLinearMap.fst ℝ X X).comp old).prod B
  have hM := map_lipschitz R.lipschitzWith (prod_hasMoment (phaseLaw_hasMoment F depth ξ history (jstep+1)).2 (std_hasMoment (E:=E)))
  let J := Prod.map (id : X×X→X×X) U
  have hU := taggedArray_measurable (d:=d) tags
  have hm := Measure.map_prod_map μ (baseMeasure d) measurable_id hU
  rw [Measure.map_id,(taggedArray_standard tags (actualMixedTags_injective H time g₁ g₂ paths hi)).map_eq] at hm
  have he : inputLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ =
      (μ.prod (stdGaussian E)).map R := by
    rw [hm,Measure.map_map R.continuous.measurable (measurable_id.prodMap hU)]
    change (μ.prod (baseMeasure d)).map (fun z=>(z.1.1,replaceProjection Q z.1.2 (U z.2))) = _
    apply congrArg (fun a=>Measure.map a (μ.prod (baseMeasure d)))
    funext z
    exact congrArg (Prod.mk z.1.1) (replaceProjection_split Q z.1.2 (U z.2))
  exact he ▸ hM
end
end ColdStartV13.VisitTerminalUnitMoment
#print axioms ColdStartV13.VisitTerminalUnitMoment.actual
