import ColdStartV13.VisitStackWholeTreeTestedRows
import ColdStartV13.VisitStackWholeTreeSlotCharts
import ColdStartV13.VisitStackWholeTreeWBookCarrier
import ColdStartV13.VisitTerminalRoughLagCard
import ColdStartV13.VisitStackWholeTreePhysicalHSTableRow
import ColdStartV13.VisitStackWholeTreePhysicalHSRootTable
import ColdStartV13.VisitStackOriginalFrozenHSBill

namespace ColdStartV13.VisitStackOriginalSelectedFrozenHSPointwise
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


private theorem untouched {m : ℕ} (C : State d m≃State d m)
    (hC : Differentiable ℝ C) (k : Fin m)
    (hOff : ∀y,readBlock k (C y).2=readBlock k y.2)
    (y : State d m) (b : Fin m→ℝ) (z : X) :
    readBlock k (dArray C y (lift b z)-lift b z)=0 := by
  let E := Equiv.refl (State d m)
  have hE : Differentiable ℝ E := differentiable_id
  have h := row_test C E hC hE k hOff y b z
  have hD : dArray E y=ContinuousLinearMap.id ℝ (ArraySpace m d) := by
    rw [dArray_slice E hE]
    exact fderiv_id
  rw [h,hD,ContinuousLinearMap.id_apply,sub_self,map_zero]

/-- The tested agent pays the literal retained table, including the
number of rows on its own ancestor chain, before ambient summation. -/
private theorem regroup {B c q a : ℝ} {n : ℕ}
    (hB : 0≤B) (hc : 0≤c) (hc₄ : c≤4) (h : 4*((n:ℝ)+1)*B≤q⁻¹^99*a)
    (G : ℝ≥0∞) :
    ENNReal.ofReal (B*c)*(((n+1:ℕ):ℝ≥0∞)*G)≤ENNReal.ofReal (q⁻¹^99*a)*G := by
  have hCast : (((n+1:ℕ):ℝ≥0∞))=ENNReal.ofReal ((n:ℝ)+1) := by
    calc
      _=ENNReal.ofReal (((n+1:ℕ):ℝ)) := (ENNReal.ofReal_natCast (n+1)).symm
      _=_ := congrArg ENNReal.ofReal (by simp only [Nat.cast_add,Nat.cast_one])
  have h' : B*c*((n:ℝ)+1)≤q⁻¹^99*a := by
    calc
      _≤(B*4)*((n:ℝ)+1) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc₄ hB) (by positivity)
      _=4*((n:ℝ)+1)*B := by ring
      _≤_ := h
  calc
    _=(ENNReal.ofReal (B*c)*(((n+1:ℕ):ℝ≥0∞)))*G := (mul_assoc _ _ _).symm
    _=ENNReal.ofReal (B*c*((n:ℝ)+1))*G := by rw [hCast,←ENNReal.ofReal_mul (mul_nonneg hB hc)]
    _≤_ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h') (by positivity)

private theorem secondC_nonneg (q a : ℝ) (ha : 0≤a) (n card : ℕ) : 0≤secondC q a n card := by
  unfold secondC VisitStackWholeNativeDerivative.firstC
  positivity

set_option maxHeartbeats 600000 in
/-- The full literal Frobenius field for the selected original chart.
Both the observed array and the tested vector are frozen before taking
the spatial derivative. The unused ambient rows have derivative zero. -/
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
      ENNReal.ofReal (hsSq basis (fderiv ℝ (fun u=>scale r hr (W u)) x))≤
        ENNReal.ofReal (D.q⁻¹^100*D.a)*G := by
  intro h S height C E₀ hChart E r hr L hE hI hInv hPos hY hZ hRows x z y b hb I hI' basis y' raw G W
  have hD : Differentiable ℝ E := hE.differentiable (by norm_num)
  have hA : 90≤D.A := by have := D.hA; omega
  have hh : h≤D.k := (Nat.sub_le D.H 1).trans (show D.H≤D.k from Nat.div_le_self _ _)
  have ha : (0:ℝ)≤D.a := D.pars.1.le
  have hB : 0≤∑j,(b j)^2 := Finset.sum_nonneg (fun j _=>sq_nonneg (b j))
  have hM : (M D.p h:ℝ)≤D.q⁻¹ := (VisitTerminalRoughLagCard.actual D).1
  have regroup_n (n : ℕ) (hn : n≤D.k) :
      let B := secondC D.q D.a n (Fintype.card (Cube D.p))*(8*(2+2*(n:ℝ)))^2
      ENNReal.ofReal (B*(∑j,(b j)^2))*(((n+1:ℕ):ℝ≥0∞)*G)≤
        ENNReal.ofReal (D.q⁻¹^99*D.a)*G := by
    intro B
    have hB₀ : 0≤B := mul_nonneg (secondC_nonneg D.q D.a ha n _) (sq_nonneg _)
    exact regroup (n:=n) hB₀ hB hb (VisitStackOriginalFrozenHSBill.row_price D hn) G
  refine VisitStackOriginalFrozenHSBill.physical_sum E hE hI r hr b z x (E raw).2 basis hM ha G ?_
  intro k
  by_cases hmk : ∃ j : Ix D.p h,slot j=k
  · obtain ⟨j,rfl⟩ := hmk
    cases j with
    | none =>
      have hRoot := VisitStackWholeTreePhysicalHSRootTable.actual D height ht choice g₁ g₂ ν
        E₀ C hChart hD hI hPos hY hZ x z y b basis hInv
      exact hRoot.trans (by simpa only [Nat.zero_add,Nat.cast_one,one_mul] using regroup_n 0 (Nat.zero_le _))
    | some j =>
      have loc (w : N D.p h) :
          (ENNReal.ofReal (hsSq basis (fderiv ℝ
            (fun u=>r (slot (some (.inl w))) • readBlock (slot (some (.inl w))) (W u)) x))≤
            ENNReal.ofReal (D.q⁻¹^99*D.a)*G) ∧
          (ENNReal.ofReal (hsSq basis (fderiv ℝ
            (fun u=>r (slot (some (.inr w))) • readBlock (slot (some (.inr w))) (W u)) x))≤
            ENNReal.ofReal (D.q⁻¹^99*D.a)*G) := by
        let i := w.val.2.1
        let l := rayPath w.val
        have hi : i∈rootIndices D.p := w.property.2
        have hl : l.length<h := by simpa only [l,rayPath,List.length_ofFn] using w.property.1
        have hw : atNode i hi l hl=w := by
          apply key_injective
          change ComparisonTableTree.Frame.nodePath i (rayPath (rayAt i l hl.le))=
            ComparisonTableTree.Frame.nodePath i (rayPath w.val)
          rw [rayPath_rayAt]
        have hd : l.length+1≤h := by omega
        have hRead : ∀y : S,
            (peek (slot (some (.inl (atNode i hi l hl)))) (C y),
              peek (slot (some (.inr (atNode i hi l hl)))) (C y))=
            actualLocalReadout D.frame g₁ g₂ (atNode i hi l hl).val zeroGain
              (draw g₁ g₂ (pack D.p h d y)) := by simpa only [hw] using fun y=>hRows y w
        obtain ⟨_,_,e,_,_,heD,heI,hTape⟩ :=
          VisitStackOriginalPhysicalWBook.actual hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode
            i i hi l hd zeroGain ν
        obtain ⟨R,P,hTag,hReal,hFib,hSmooth,hUnit,hWeight,hSmall,hMix,he,hLeft,hRight⟩ :=
          VisitStackWholeTreeChronoTestedInput.actual hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode
            i i hi l hd g₁ g₂ (1/2) zeroGain E₀ C hChart e hTape hRead
        let j₁ : Idx (l.length+1) := (Sum.inr false : Idx l.length ⊕ Bool)
        let j₂ : Idx (l.length+1) := (Sum.inr true : Idx l.length ⊕ Bool)
        have hLeft' := VisitStackWholeTreePhysicalHSTableRow.actual D height i i hi l hd R P hTag
          hReal hFib hSmooth hUnit hWeight hSmall hMix e he heD heI E hPos hD hI j₁
          hInv hLeft ht choice zeroGain g₁ g₂ x z y b basis
        have hRight' := VisitStackWholeTreePhysicalHSTableRow.actual D height i i hi l hd R P hTag
          hReal hFib hSmooth hUnit hWeight hSmall hMix e he heD heI E hPos hD hI j₂
          hInv hRight ht choice zeroGain g₁ g₂ x z y b basis
        rw [←hw]
        exact ⟨hLeft'.trans (regroup_n (l.length+1) (hd.trans hh)),
          hRight'.trans (regroup_n (l.length+1) (hd.trans hh))⟩
      cases j with
      | inl w => exact (loc w).1
      | inr w => exact (loc w).2
  · have hOff : ∀y : S,readBlock k (E y).2=readBlock k y.2 :=
      VisitStackWholeTreeSlotCharts.off E₀ k (fun j hj=>hmk ⟨j,hj⟩)
    have h0 : (fun u : X=>r k • readBlock k (W u))=(fun _=>0) := by
      funext u
      change r k • readBlock k (dArray E (E.symm (u,(E raw).2)) (lift b z)-lift b z)=0
      rw [untouched E hD k hOff _ b z,smul_zero]
    rw [h0]
    simp [hsSq]

end
end ColdStartV13.VisitStackOriginalSelectedFrozenHSPointwise
#print axioms ColdStartV13.VisitStackOriginalSelectedFrozenHSPointwise.actual
