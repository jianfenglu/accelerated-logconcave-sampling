import ColdStartV13.VisitImpulseCompactObservedTest
import ColdStartV13.VisitImpulseJointLagContinuity

namespace ColdStartV13.VisitImpulseCompactLagMeas
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitImpulseCompactLagRead ColdStartV13.VisitImpulseCompactObservedTest
open ColdStartV13.VisitImpulseJointLagContinuity ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitImpulseNativeLagBill ColdStartV13.VisitImpulseNativeNonzeroAdjoint
open ColdStartV13.LocalZeroGainBlock ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.ClockScheduledRetainedColumn
open scoped ENNReal NNReal ContDiff
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => ArraySpace (Total p (h+1)+1) d
local notation "Z" => ArraySpace (M p h) d

theorem pA_cont (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (e : Fin (Total p (h+1)+1)→ℝ) (j : Fin (ClockScheduledRetainedColumn.size p (h+1))) :
    Continuous (pA (d:=d) μ β e j) := by
  let zβ : Y→X := fun y=>z μ β (normalizedRead β e y)
  have hz : Continuous zβ := (z_C1 μ hβ).continuous.comp (normalizedRead β e).continuous
  have hi : Continuous (fun v : Y=>innerSL ℝ v) := (innerSL (E:=Y) ℝ).continuous
  let E : (Y→L[ℝ]ℝ)→L[ℝ](B→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ B Y ℝ).flip (putPair (d:=d) j)
  change Continuous (fun y : Y=>E (innerSL ℝ (lift e (zβ y))))
  exact E.continuous.comp (hi.comp ((lift e).continuous.comp hz))

/-- Measurability of the actual compact mark from its true padded
renderer, whose right inverse chooses no probability law and changes
no clock variable. All regularity inputs are local original chart
primitives, not a second analytic moment assumption. -/
theorem mark_cont (F : Frame p q L X) (g₁ g₂ : ℝ) (u : Icc (0:ℝ) 1) (x : X)
    (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (ζ : Reduction p (h+1)) (s : ℝ) (w : N p h) {k : NNReal} (hk : k<1)
    (hF : ∀ t : ℝ,0<t→t≤1→ContDiff ℝ 2 (F.force t)) :
    let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
    let e := full β (retained p (h+1) ζ s)
    let K := select (p:=p) (h:=h)
    LipschitzWith k (correction F hr.1 hr.2 u) →
      Continuous (compactMark F g₁ g₂ u x μ β (e ∘ K) w) := by
  intro hr e K hLip
  let R := keep (d:=d) K
  let Φ := phi0 F hr.1 hr.2 u
  let C := fun y : Y=>
    (VisitCoefficientFreshPhysicalCenter.center F x w.val.2.1 (rayPath w.val) y,
      readBlock (noise (tag w)).castSucc y,readBlock (active (tag w)).castSucc y)
  have hC : Continuous C := (center_cont F x w.val.2.1 (rayPath w.val)).prodMk
    ((readBlock _).continuous.prodMk (readBlock _).continuous)
  let P := pA (d:=d) μ β e (tag w)
  let H := fun y : Y=>hhatCLM (fun z=>Φ ((C y).1,z)) (P y) (C y).2
  have hH : Continuous H := native_hhat_continuous F hr.1 hr.2 u hk hLip hF C hC P
    (pA_cont μ hβ e (tag w))
  have hEq : H=compactMark F g₁ g₂ u x μ β (e ∘ K) w ∘ R :=
    funext (fun y=>mark_native F g₁ g₂ u x y μ β ζ s w)
  have hRR : R.comp R.adjoint=ContinuousLinearMap.id ℝ Z := keep_coisometry K
  have hf : compactMark F g₁ g₂ u x μ β (e ∘ K) w=H ∘ R.adjoint := by
    funext b
    have hb : R (R.adjoint b)=b := congrArg (fun A : Z→L[ℝ]Z=>A b) hRR
    change _=H (R.adjoint b)
    rw [hEq,Function.comp_apply,hb]
  rw [hf]
  exact hH.comp R.adjoint.continuous

end
end ColdStartV13.VisitImpulseCompactLagMeas
#print axioms ColdStartV13.VisitImpulseCompactLagMeas.mark_cont
