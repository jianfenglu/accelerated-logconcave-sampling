import ColdStartV13.VisitStackOriginalInitialGeometry
import ColdStartV13.VisitStackWholeTreeSlotCharts
import ColdStartV13.VisitStackWholeTreePhysicalRadius
import ColdStartV13.VisitStackWholeTreePhysicalInverse
import ColdStartV13.VisitStackOriginalFullW
import ColdStartV13.VisitStackWholeTreeMixedPrice

namespace ColdStartV13.VisitStackWholeTreeRootPhysicalRow
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalFullArrayPack (native)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackWholeTreePhysicalInverse (Row)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius at_slot)
open ColdStartV13.VisitStackOriginalFullW (fitted_eq)
open ColdStartV13.ScheduledComparisonLaw
open scoped NNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The true physical root of the selected complete chart is the native
continuous B_c endpoint at c=1/2, with unit radius and the original
geometry precision. This is the sole root slot, not one per path. -/
theorem actual {A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (ν : Measure X) [IsProbabilityMeasure ν]
    (g₁ g₂ : ℝ) (E₀ : ColdStartV13.VisitTerminalAllNodeTape.B (s*A) h d≃
      ColdStartV13.VisitTerminalAllNodeTape.B (s*A) h d)
    (C : State d (M (s*A) h)≃State d (M (s*A) h))
    (hC : C=native (E₀.trans (shearPack (1/2)))) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let S := State d (M (s*A) h)
    let q := Precision.q A K
    let a := Precision.a A K
    let T : NNReal := ⟨264241152*q⁻¹^11*a,by
      have hq : 0<Precision.q A K := Precision.q_pos (by omega)
      have ha : 0<Precision.a A K := Precision.a_pos (by omega)
      positivity⟩
    (∀y : S,(C y).1=rootReadout F g₁ g₂ 1
      (draw g₁ g₂ (VisitTerminalFullArrayPack.pack (s*A) h d y))) →
    (∀y : S,(C y).1=y.1+(1/2:ℝ) • peek (slot none) (C y)) →
    Nonempty (Row (native E₀) (physicalRadius q) (slot none) T) := by
  intro F S q a T hY hZ
  obtain ⟨b,e,_,_,hFib,_,hW,hB,hM,_,_,_,hEq,hRead⟩ :=
    VisitStackOriginalInitialGeometry.actual (depth:=h) hA hK hdy hCut hk hSC hU hLip x₀ hmode
      (1/2) ⟨by norm_num,le_rfl⟩ ν
  let P : Program X 0 := .root (1/2) b
  let r : Slots (M (s*A) h) 0 := .root (slot none)
  let hr : r.rows.Nodup := List.nodup_singleton _
  obtain ⟨c,hX,hObs,_,_⟩ := native_equiv P hFib
  have hChart : VisitNativeTraceReinsertion.chart r hr e=fullFor r hr c :=
    fitted_eq r hr P e c hEq hX hObs
  have hInit (z : Input (s*A) (h+1) d) : rootReadout F g₁ g₂ 1 z=
      z.1.1+(1/2:ℝ) • (e (z.1.1,comparisonZ g₁ g₂ z)).2 := by
    simpa only [show 2*(1/2:ℝ)=1 by norm_num] using hRead g₁ g₂ z
  have hSame : ∀y : S,readBlock (slot none) (native E₀ y).2=
      readBlock (slot none) (VisitNativeTraceReinsertion.chart r hr e y).2 :=
    VisitStackWholeTreeSlotCharts.root F g₁ g₂ E₀ C hC hY hZ e hInit
  rw [hChart] at hSame
  have hRad (j : Idx 0) : physicalRadius q (label r j)=relativeRadius .root j := by
    cases j
    exact at_slot q (none : Ix (s*A) h)
  have hMix : LipschitzWith T (mixedDisp .root P) :=
    VisitStackWholeTreeMixedPrice.actual hA hK hdy hCut (by omega : 0≤K) .root P hW hB hM
  exact ⟨⟨0,r,hr,.root,P,c,(),rfl,hX,hObs,hSame,hRad,hMix⟩⟩

end
end ColdStartV13.VisitStackWholeTreeRootPhysicalRow
#print axioms ColdStartV13.VisitStackWholeTreeRootPhysicalRow.actual
