import ColdStartV13.VisitStackOriginalSelectedSharpWPointwise
import ColdStartV13.VisitStackOriginalSelectedFrozenHSPointwise

namespace ColdStartV13.VisitStackOriginalSelectedCombinedStack
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitAncestralStack (rayAt rayPath_rayAt)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath actualLocalReadout)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitNativeChronologicalBridge (dArray dArray_slice)
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitStackAuxiliaryFullChronology (atNode)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitStackWholeTreeTestedRows (row_test)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitStackWholeNativeDerivative (secondC)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open scoped ENNReal BigOperators ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d



/-- The two geometric parts of the real selected stack use the same
raw array, preshear, frozen observed coordinates and tested column.
The factor 2 comes from combining the two squared bounds and has no
ambient energy or coordinate cardinal cost. -/
theorem actual (D : Data d) (g₁ g₂ : ℝ) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (choice : D.ClockChoice) (ν : Measure X) [IsProbabilityMeasure ν] :
    let h := D.H-1
    let S := State d (M D.p h)
    ∀ (height : D.H=h+1) (C : S≃S) (E₀ : B D.p h d≃B D.p h d)
      (_hChart : C=native (E₀.trans (shearPack (1/2)))),
    let E : S≃S := native E₀
    let r : Fin (M D.p h)→ℝ := physicalRadius D.q (p:=D.p) (h:=h)
    let hr := fun k=>(bounds D.frame k).1.ne'
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
    ContDiff ℝ 2 E → Differentiable ℝ E.symm →
    LipschitzWith 2 ((L.symm.toEquiv.trans E).trans L.toEquiv).symm →
    (∀x : S,(E x).1=x.1) →
    (∀x : S,(C x).1=rootReadout D.frame g₁ g₂ 1 (draw g₁ g₂ (pack D.p h d x))) →
    (∀x : S,(C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x)) →
    (∀x : S,∀w : N D.p h,
      (peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
        actualLocalReadout D.frame g₁ g₂ w.val zeroGain (draw g₁ g₂ (pack D.p h d x))) →
    ∀ (x z : X) (y : ArraySpace (Total D.p D.H+1) d)
      (b : Fin (M D.p h)→ℝ), (∑j,(b j)^2≤4) →
      ∀ {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X),
      let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) height) ▸ y
      let raw : S := (x,keep (select (p:=D.p) (h:=h)) y')
      let G : ℝ≥0∞ := weighted t (fun a=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x a y z))
      let W : X→ArraySpace (M D.p h) d := fun u : X=>dArray E (E.symm (u,(E raw).2)) (lift b z)-lift b z
      let V := dArray E raw (lift b z)-lift b z
      ENNReal.ofReal (‖V‖^2+hsSq basis (fderiv ℝ (fun u=>scale r hr (W u)) x))≤
        2*(ENNReal.ofReal (D.q⁻¹^100*D.a)*G) := by
  intro h S height C E₀ hChart E r hr L hE hI hInv hPos hY hZ hRows x z y b hb I hI' basis y' raw G W V
  have hD : Differentiable ℝ E := hE.differentiable (by norm_num)
  have hw : ENNReal.ofReal (‖V‖^2)≤ENNReal.ofReal (D.q⁻¹^100*D.a)*G :=
    VisitStackOriginalSelectedSharpWPointwise.actual D g₁ g₂ ht choice ν
      height C E₀ hChart hD hY hZ hRows x z y b hb
  let F : X→L[ℝ]ArraySpace (M D.p h) d := fderiv ℝ (fun u=>scale r hr (W u)) x
  have hh : ENNReal.ofReal (hsSq basis F)≤ENNReal.ofReal (D.q⁻¹^100*D.a)*G :=
    VisitStackOriginalSelectedFrozenHSPointwise.actual D g₁ g₂ ht choice ν
      height C E₀ hChart hE hI hInv hPos hY hZ hRows x z y b hb basis
  have hF : 0≤hsSq basis F := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  change ENNReal.ofReal (‖V‖^2+hsSq basis F)≤_
  rw [ENNReal.ofReal_add (sq_nonneg ‖V‖) hF]
  exact (add_le_add hw hh).trans_eq (two_mul _).symm

end
end ColdStartV13.VisitStackOriginalSelectedCombinedStack
#print axioms ColdStartV13.VisitStackOriginalSelectedCombinedStack.actual
