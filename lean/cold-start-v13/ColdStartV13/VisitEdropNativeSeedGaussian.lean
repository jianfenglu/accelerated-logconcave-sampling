import ColdStartV13.VisitEdropRawGaussianCoupling
import ColdStartV13.VisitEdropOriginalPairPack
import ColdStartV13.VisitImpulseActualStaticConsumer
import ColdStartV13.PhysicalLengthReplay

namespace ColdStartV13.VisitEdropNativeSeedGaussian
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitImpulseSourceEntropy
open ColdStartV13.VisitImpulseActualSourceParameters ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitEdropActualNoiseColumn ColdStartV13.VisitEdropActualNoiseLayout
open ColdStartV13.VisitEdropRawGaussianCoupling ColdStartV13.VisitMeanForceOriginalPairProjection
open ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.VisitEdropOriginalPairPack ColdStartV13.VisitRankOneGaussian
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.PhysicalLengthReplay ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ComparisonMomentStep
open scoped BigOperators
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "I" => Input p (h+1) d

/-- Real j=0 entrance: the actual old Gaussian pair, on the true native
array, has exactly the standard product law. The distinguished spare
and all physically selected W and G rows are present. -/
theorem actual (hp : 1≤p) (g₁ g₂ : ℝ) :
    ((seedLaw d).prod (baseLaw p (h+1) d)).map (compiled g₁ g₂ : I→State d (M p h)) =
      (stdGaussian X).prod (stdGaussian A) := by
  let H := h+1
  let nw := size p h
  let n := (paddedRows p H nw g₁ g₂).length
  let eqn : n+1=M p h := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
  let a := paddedCoeff p H nw g₁ g₂
  let Q := lift (d:=d) (nativeAxis p h g₁ g₂)
  have hMass : ∑ j,a j^2≤1 :=
    (paddedCoeff_mass p H nw hp g₁ g₂).trans (by norm_num)
  have hNorm : ∑ j,nativeAxis p h g₁ g₂ j^2=1 :=
    (cast_coeff eqn (spareCompletion a) (Fin.last n)).1.trans (spareCompletion_unit a hMass)
  have hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X := lift_isometry _ hNorm
  let u : Old p h→ℝ := actualDirection p H g₁ g₂
  let j : Fin (M p h) ↪ (Old p h⊕Old p h) := layout (p:=p) (h:=h)
  let r : Old p h ↪ Fin (M p h) := leftEmb (p:=p) (h:=h)
  have hCol : column j u=nativeAxis p h g₁ g₂ := by
    change column (layout (p:=p) (h:=h)) (actualDirection p H g₁ g₂)=_
    rw [←directionAtLength_actual]
    exact VisitEdropActualNoiseColumn.actual g₁ g₂
  have hPair := VisitEdropRawGaussianCoupling.gathered (d:=d) (seedLaw d) j r
    (layout_left (p:=p) (h:=h)) (outside_left (p:=p) (h:=h)) u
  change ((seedLaw d).prod (baseLaw p H d)).map (compiled g₁ g₂ : I→State d (M p h))=
    liftInput (seedLaw d) (stdGaussian A) id (lift (d:=d) (column j u)) at hPair
  rw [hCol] at hPair
  refine hPair.trans ?_
  exact lift_reference (stdGaussian X) (stdGaussian A) id measurable_id
    ⟨measurable_id.aemeasurable,Measure.map_id⟩ Q hQ

theorem moment (hp : 1≤p) (g₁ g₂ : ℝ) :
    HasMoment (((seedLaw d).prod (baseLaw p (h+1) d)).map
      (compiled g₁ g₂ : I→State d (M p h))) := by
  rw [actual hp]
  exact prod_hasMoment std_hasMoment std_hasMoment

end
end ColdStartV13.VisitEdropNativeSeedGaussian
#print axioms ColdStartV13.VisitEdropNativeSeedGaussian.actual
#print axioms ColdStartV13.VisitEdropNativeSeedGaussian.moment
