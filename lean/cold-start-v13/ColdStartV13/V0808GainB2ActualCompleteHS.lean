import ColdStartV13.V0808GainB2PreshearInverse

/-! Final deterministic Frobenius estimate of the genuine complete
preshear against the original retained weighted curvature table.
Every row is priced on the inverse of the same complete chart.
This is the manuscript B2 geometry bill, not the gain integral. -/
namespace ColdStartV13.V0808GainB2ActualCompleteHS
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitAncestralStack (rayAt rayPath_rayAt)
open ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout rayPath)
open ColdStartV13.VisitNativeTraceRead (Slots peek)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N Ix slot key_injective)
open ColdStartV13.V0808GainPhysicalSlots (atNode fullSlots rows_nodup)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitNativeChronologicalBridge (dArray label)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackPhysicalJetField (smooth_mono)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.V0808GainB2SelectedActual (secondC)
open scoped ContDiff ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1050000
variable {d h : ℕ}
local notation "X" => Space d

/-- The complete chart's actual full Frobenius bill; the root and both
local endpoint rows are charged to the very same retained table. -/
theorem actual (D : Data d) (height : D.H=h+1)
    (E₀ : B D.p h d≃B D.p h d)
    (hE : ContDiff ℝ 3 (native E₀)) (hI : ContDiff ℝ 3 (native E₀).symm)
    (hPos : ∀ y : State d (M D.p h),(native E₀ y).1=y.1)
    (hRoot : ∀ y : State d (M D.p h), rootReadout D.frame 0 0 1 (draw 0 0 (pack D.p h d y))=
      y.1+(1/2:ℝ) • peek (slot none) (native E₀ y))
    (hLocal : ∀ (y : State d (M D.p h)) (w : N D.p h),
      (peek (slot (some (.inl w))) (native E₀ y),peek (slot (some (.inr w))) (native E₀ y))=
        actualLocalReadout D.frame 0 0 w.val zeroGain (draw 0 0 (pack D.p h d y)))
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (choice : D.ClockChoice)
    (x z : X) (y : ArraySpace (Total D.p D.H+1) d)
    (b : Fin (M D.p h)→ℝ) (hb : ∑j,(b j)^2≤4)
    {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X) :
    let E := native E₀
    let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
    let hs := fun k=>(bounds D.frame k).1.ne'
    let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) height) ▸ y
    let raw := (x,keep (select (p:=D.p) (h:=h)) y')
    let Htable := weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z))
    let W := fun u : X=>dArray E (E.symm (u,(E raw).2)) (lift b z)-lift b z
    ENNReal.ofReal (hsSq basis (fderiv ℝ (fun u=>scale sr hs (W u)) x))≤
      ENNReal.ofReal (D.q⁻¹^100*D.a)*Htable := by
  intro E sr hs y' raw Htable W
  have h₁ : Differentiable ℝ E := hE.differentiable (by norm_num)
  have h₂ : Differentiable ℝ E.symm := hI.differentiable (by norm_num)
  obtain ⟨_,hInv⟩ := V0808GainB2PreshearInverse.actual D height E₀ hPos hRoot hLocal
  have hh : h≤D.k := by
    have hH : D.H≤D.k := Nat.div_le_self _ _
    omega
  let rowBound := fun (k : Fin (M D.p h)) (n : ℕ)=>
    ENNReal.ofReal (hsSq basis (fderiv ℝ (fun u=>sr k • readBlock k (W u)) x))≤
      ENNReal.ofReal ((secondC D.q D.a n (Fintype.card (Cube D.p))*
        (8*(2+2*(n:ℝ)))^2)*(∑k,(b k)^2))*(((n+1:ℕ):ℝ≥0∞)*Htable)
  have hRoot' : rowBound (slot none) 0 := by
    obtain ⟨f,e,hReal,hSmooth,hUnit,hW,hSmall,hMix,he,heD,heI,hRad,hRow⟩ :=
      V0808GainB2PreshearStamps.root D E hRoot
    let P : Program X 0 := .root (1/2) f
    let r : Slots (M D.p h) 0 := .root (slot none)
    let hr : r.rows.Nodup := List.nodup_singleton _
    have hCharge := (V0808GainB2WholeTableCharge.root_charge D height f ht choice 0 0 x z y).2
    exact V0808GainB2WholeTable.charged_row D height (Nat.zero_le D.k) .root P
      (smooth_mono (by norm_num) P hSmooth) hReal hUnit hW hMix hSmall r hr e he heD heI
      E hPos h₁ h₂ (():Idx 0) hRow hRad t choice x z y b basis hInv hCharge
  have hLocal' (w : N D.p h) :
      ∃ n≤D.k,rowBound (slot (some (.inl w))) n ∧ rowBound (slot (some (.inr w))) n := by
    let i := w.val.2.1
    let l := rayPath w.val
    have hi : i∈rootIndices D.p := w.property.2
    have hl : l.length<h := by simpa only [l,rayPath,List.length_ofFn] using w.property.1
    have hw : atNode i hi l hl=w := by
      apply key_injective
      change ComparisonTableTree.Frame.nodePath i (rayPath (rayAt i l hl.le))=
        ComparisonTableTree.Frame.nodePath i (rayPath w.val)
      rw [rayPath_rayAt]
    have hPorts (y₀ : State d (M D.p h)) :
      (peek (slot (some (.inl (atNode i hi l hl)))) (E y₀),
       peek (slot (some (.inr (atNode i hi l hl)))) (E y₀))=
        actualLocalReadout D.frame 0 0 (atNode i hi l hl).val zeroGain
          (draw 0 0 (pack D.p h d y₀)) := by
      rw [hw]
      exact hLocal y₀ w
    obtain ⟨R,P,e,hTag,hReal,hSmooth,hUnit,hW,hSmall,hMix,he,heD,heI,hRad,hRows⟩ :=
      V0808GainB2PreshearStamps.endpoint D E i hi l hl hPorts
    let hd : (i::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let r := fullSlots i hi (i::l) hd
    let hr := rows_nodup i hi (i::l) hd
    have hn : l.length+1≤D.k := by omega
    have hCharge := V0808GainB2WholeTableCharge.tagged_charge D height i i hi l hd R P hTag
      hUnit ht choice zeroGain 0 0 x z y
    have hTest (j : Bool) : rowBound (label r (.inr j)) (l.length+1) :=
      V0808GainB2WholeTable.charged_row D height hn R P (smooth_mono (by norm_num) P hSmooth) hReal
        hUnit hW hMix hSmall r hr e he heD heI E hPos h₁ h₂ (.inr j) (hRows j) hRad
        t choice x z y b basis hInv hCharge
    rw [←hw]
    exact ⟨l.length+1,hn,hTest false,hTest true⟩
  apply V0808GainB2WholeTable.actual D height E₀ (hE.of_le (by norm_num)) h₂ t choice x z y b hb basis
  intro j
  change ∃ n≤D.k,rowBound (slot j) n
  cases j with
  | none => exact ⟨0,Nat.zero_le _,hRoot'⟩
  | some j =>
    cases j with
    | inl w =>
      obtain ⟨n,hn,hW,_⟩ := hLocal' w
      exact ⟨n,hn,hW⟩
    | inr w =>
      obtain ⟨n,hn,_,hG⟩ := hLocal' w
      exact ⟨n,hn,hG⟩

/-- There is one original complete E₀ for all probes, clocks and
retained states, with the proved Frobenius/table bill. -/
theorem complete (D : Data d) (h : ℕ) (height : D.H=h+1) :
    ∃ E₀ : B D.p h d≃B D.p h d,
      let S := State d (M D.p h)
      let E := native E₀
      let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
      let hs := fun k=>(bounds D.frame k).1.ne'
      ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      (∀ y : S,(E y).1=y.1) ∧
      (∀ y : S,rootReadout D.frame 0 0 1 (draw 0 0 (pack D.p h d y))=
        y.1+(1/2:ℝ) • peek (slot none) (E y)) ∧
      (∀ (y : S) (w : N D.p h),
        (peek (slot (some (.inl w))) (E y),peek (slot (some (.inr w))) (E y))=
          actualLocalReadout D.frame 0 0 w.val zeroGain (draw 0 0 (pack D.p h d y))) ∧
      ∀ {t : ℝ},t∈Icc 0 (1/2)→∀ (choice : D.ClockChoice) (x z : X)
        (y : ArraySpace (Total D.p D.H+1) d) (b : Fin (M D.p h)→ℝ), (∑j,(b j)^2≤4) →
        ∀ {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X),
          let y' : ArraySpace (Total D.p (h+1)+1) d :=
            (congrArg (fun k=>Total D.p k+1) height) ▸ y
          let raw := (x,keep (select (p:=D.p) (h:=h)) y')
          let Htable := weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z))
          let W := fun u : X=>dArray E (E.symm (u,(E raw).2)) (lift b z)-lift b z
          ENNReal.ofReal (hsSq basis (fderiv ℝ (fun u=>scale sr hs (W u)) x))≤
            ENNReal.ofReal (D.q⁻¹^100*D.a)*Htable := by
  obtain ⟨E₀,hE,hI,hPos,hRoot,hLocal⟩ := V0808GainB2PreshearStamps.complete D h
  refine ⟨E₀,hE,hI,hPos,hRoot,hLocal,?_⟩
  intro t ht choice x z y b hb I hI' basis
  exact actual D height E₀ hE hI hPos hRoot hLocal ht choice x z y b hb basis

#print axioms actual
#print axioms complete
#assert_standard_axioms ColdStartV13.V0808GainB2ActualCompleteHS.actual
#assert_standard_axioms ColdStartV13.V0808GainB2ActualCompleteHS.complete
end
end ColdStartV13.V0808GainB2ActualCompleteHS
