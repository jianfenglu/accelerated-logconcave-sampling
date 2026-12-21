import ColdStartV13.VisitEdropRawGaussianCoupling
import ColdStartV13.VisitEdropOriginalPairPack
import ColdStartV13.VisitImpulseActualStaticConsumer

namespace ColdStartV13.VisitEdropNativeInputLaw
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitImpulseSourceEntropy
open ColdStartV13.VisitImpulseActualSourceParameters ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitEdropRawGaussianCoupling ColdStartV13.VisitEdropActualNoiseColumn
open ColdStartV13.VisitEdropActualNoiseLayout ColdStartV13.VisitEdropOriginalPairPack
open ColdStartV13.VisitMeanForceGaussianPairRows ColdStartV13.VisitMeanForceOriginalPairProjection
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d (M p h)
local notation "I" => Input p (h+1) d

/-- The canonical old phase and genuine independent original pair of
Gaussian arrays induce exactly the native tagged β=1 entropy input.
The native last spare and the physical bank are included. -/
theorem actual (F : Frame p q L X) (hp : 1≤p) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ) :
    let H := h+1
    let nw := size p h
    let n := (paddedRows p H nw g₁ g₂).length
    let ζ : Fin n→ℝ := fun _=>1
    let eqn : n+1=M p h := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
    let μ := reindex eqn (inputLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ)
    let P := phaseLaw F h ξ history (jstep+1)
    (P.prod (baseLaw p H d)).map (compiled g₁ g₂ : I→E)=μ := by
  intro H nw n ζ eqn μ P
  let : IsProbabilityMeasure P := (phaseLaw_hasMoment F h ξ history (jstep+1)).1
  let e₀ := spareCompletion (reduced (paddedCoeff p H nw g₁ g₂) ζ)
  let e := fun j : Fin (M p h)=>e₀ (j.cast eqn.symm)
  let Q := lift (d:=d) e
  let Y := taggedArray (d:=d) (actualMixedTags H time g₁ g₂ (paths p h))
  let Y' : Realization d→ArraySpace (M p h) d := eqn ▸ Y
  have hζ₀ (i : Fin n) : 0≤ζ i := by norm_num [ζ]
  have hζ₁ (i : Fin n) : ζ i≤1 := by norm_num [ζ]
  obtain ⟨_,_,_,hY,hIn⟩ := VisitImpulseActualSourceParameters.source (ξ:=ξ)
    F h history jstep H nw time hp g₁ g₂ (paths p h) (paths_inj p h) ζ hζ₀ hζ₁ rfl
  have hIn' : μ=liftInput P (baseMeasure d) Y' Q := by
    change reindex eqn (inputLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ)=_
    rw [hIn]
    exact cast_source eqn P (baseMeasure d) Y e₀
  have hStandard := cast_standard eqn (baseMeasure d) Y hY
  have hEq : (baseMeasure d).map Y'=
      (stdGaussian (ArraySpace (M p h) d)).map id := by
    rw [Measure.map_id]
    exact hStandard.map_eq
  have hμ : μ=liftInput P (stdGaussian (ArraySpace (M p h) d)) id Q :=
    hIn'.trans (liftInput_eq P (baseMeasure d) _ (cast_measurable eqn Y (taggedArray_measurable _))
      measurable_id hEq Q)
  let u : Old p h→ℝ := actualDirection p H g₁ g₂
  let j : Fin (M p h) ↪ (Old p h⊕Old p h) := layout (p:=p) (h:=h)
  let r : Old p h ↪ Fin (M p h) := leftEmb (p:=p) (h:=h)
  have hCol : column j u=e := by
    change column (layout (p:=p) (h:=h)) (actualDirection p H g₁ g₂)=e
    rw [←directionAtLength_actual,VisitEdropActualNoiseColumn.actual]
    exact (same_axis (p:=p) (h:=h) g₁ g₂).symm
  have hPair := VisitEdropRawGaussianCoupling.gathered (d:=d) P j r
    (layout_left (p:=p) (h:=h)) (outside_left (p:=p) (h:=h)) u
  change (P.prod (baseLaw p H d)).map (compiled g₁ g₂ : I→E)=
    liftInput P (stdGaussian (ArraySpace (M p h) d)) id (lift (d:=d) (column j u)) at hPair
  rw [hCol] at hPair
  exact hPair.trans hμ.symm

end
end ColdStartV13.VisitEdropNativeInputLaw
#print axioms ColdStartV13.VisitEdropNativeInputLaw.actual
