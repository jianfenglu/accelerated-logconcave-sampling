import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainFullLocalRow
import ColdStartV13.V0808GainFullRootRow
import ColdStartV13.V0808GainFullCount

/-! A bound for the global, complete pre-shear E₀ itself, not for a root surrogate. Coordinate differentiation is valid for arbitrary original ambient states; the physical table weight is absorbed once after the entire row sum. -/
namespace ColdStartV13.V0808GainFullTerminalW
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N slot Ix key_injective)
open ColdStartV13.V0808GainPhysicalSlots (atNode)
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout rayPath)
open ColdStartV13.VisitAncestralStack (rayAt rayPath_rayAt)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalFullArrayPack (pack native fill outside)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.V0808GainPhysicalWCoeff (firstC k_le_qInv)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

theorem actual (D : Data d) (H : D.H=h+1) (E₀ : B D.p h d≃B D.p h d)
    (hE : Differentiable ℝ (native E₀))
    (hZ : ∀ y : State d (M D.p h),
      rootReadout D.frame 0 0 1 (draw 0 0 (pack D.p h d y))=y.1+(1/2:ℝ) • peek (slot none) (native E₀ y))
    (hRows : ∀ (y : State d (M D.p h)) (w : N D.p h),
      (peek (slot (some (.inl w))) (native E₀ y),peek (slot (some (.inr w))) (native E₀ y))=
      actualLocalReadout D.frame 0 0 w.val zeroGain (draw 0 0 (pack D.p h d y)))
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : D.ClockChoice) (x z : X)
    (y : ArraySpace (Total D.p D.H+1) d) (b : Fin (M D.p h)→ℝ) (hb : ∑j,(b j)^2≤4) :
    ENNReal.ofReal (‖displacement (native E₀) b (take H (x,y)) z‖^2)≤
      ENNReal.ofReal (D.q⁻¹^100*D.a)*
        weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t u x k y z)) := by
  classical
  let S := State d (M D.p h)
  let raw := take H (x,y)
  let G := weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t u x k y z))
  let V := dArray (native E₀) raw (lift b z)-lift b z
  have hk := k_le_qInv D
  have hq : (2:ℝ)≤D.q⁻¹ := (show (2:ℝ)≤D.k by exact_mod_cast (show 2≤D.k by have := D.k16;omega)).trans hk
  have hM : (M D.p h:ℝ)≤D.q⁻¹ := by
    rw [show h=D.H-1 by omega]
    exact V0808GainFullCount.actual D
  have hH : h≤D.k := by
    have hp : D.H≤D.k := Nat.div_le_self _ _
    omega
  refine V0808GainFullRowPay.actual D.k hq D.pars.1.le hM hk V G ?_
  intro k
  by_cases hm : ∃ j : Ix D.p h,slot j=k
  · obtain ⟨j,rfl⟩ := hm
    cases j with
    | none =>
      obtain ⟨F,hF,hRead,hPrice⟩ := V0808GainFullRootRow.actual D H ht u
      have hEq (s : S) : readBlock (slot none) (native E₀ s).2=readBlock (slot none) (F s).2 := by
        have hz := add_left_cancel ((hZ s).symm.trans (hRead s))
        have hs := congrArg (fun w : X=>(2:ℝ) • w) hz
        change peek (slot none) (native E₀ s)=peek (slot none) (F s)
        simpa only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using hs
      have hPrice' : ENNReal.ofReal (‖dArray F raw (lift b z)-lift b z‖^2)≤
          ENNReal.ofReal (4*firstC D.q D.a 0*(((0:ℕ):ℝ)+1))*G := by
        simpa only [raw,G,displacement,Nat.cast_zero] using hPrice x z y b hb
      exact ⟨0,Nat.zero_le _,(ENNReal.ofReal_le_ofReal
        (V0808GainFullRowPay.coordinate (native E₀) F hE hF _ hEq raw b z)).trans hPrice'⟩
    | some j =>
      have loc (w : N D.p h) :
          ∃ n≤D.k,
            (ENNReal.ofReal (‖readBlock (slot (some (.inl w))) V‖^2)≤
              ENNReal.ofReal (4*firstC D.q D.a n*((n:ℝ)+1))*G) ∧
            (ENNReal.ofReal (‖readBlock (slot (some (.inr w))) V‖^2)≤
              ENNReal.ofReal (4*firstC D.q D.a n*((n:ℝ)+1))*G) := by
        let i := w.val.2.1
        let l := rayPath w.val
        have hi : i∈rootIndices D.p := w.property.2
        have hl : l.length<h := by simpa only [l,rayPath,List.length_ofFn] using w.property.1
        have hw : atNode i hi l hl=w := by
          apply key_injective
          change ComparisonTableTree.Frame.nodePath i (rayPath (rayAt i l hl.le))=
            ComparisonTableTree.Frame.nodePath i (rayPath w.val)
          rw [rayPath_rayAt]
        obtain ⟨F,hF,hRead,hPrice⟩ := V0808GainFullLocalRow.actual D H i hi l hl
        rw [hw] at hRead
        have hL (s : S) :
            readBlock (slot (some (.inl w))) (native E₀ s).2=readBlock (slot (some (.inl w))) (F s).2 :=
          congrArg (fun p : X×X=>p.1) ((hRows s w).trans (hRead s).symm)
        have hR (s : S) :
            readBlock (slot (some (.inr w))) (native E₀ s).2=readBlock (slot (some (.inr w))) (F s).2 :=
          congrArg (fun p : X×X=>p.2) ((hRows s w).trans (hRead s).symm)
        have hW := hPrice ht u x z y b hb
        exact ⟨l.length+1,(by omega), (ENNReal.ofReal_le_ofReal
          (V0808GainFullRowPay.coordinate (native E₀) F hE hF _ hL raw b z)).trans hW,
          (ENNReal.ofReal_le_ofReal
          (V0808GainFullRowPay.coordinate (native E₀) F hE hF _ hR raw b z)).trans hW⟩
      cases j with
      | inl w=>obtain ⟨n,hn,h,_⟩ := loc w;exact ⟨n,hn,h⟩
      | inr w=>obtain ⟨n,hn,_,h⟩ := loc w;exact ⟨n,hn,h⟩
  · have hoff (s : S) : readBlock k (native E₀ s).2=readBlock k s.2 := by
      change peek k (s+fill D.p h d (E₀ (pack D.p h d s)-pack D.p h d s))=peek k s
      rw [map_add,outside k (fun j hj=>hm ⟨j,hj⟩),add_zero]
    have hz : readBlock k V=0 := V0808GainFullRowPay.off (native E₀) hE k hoff raw b z
    exact ⟨0,Nat.zero_le _,by rw [hz];simp⟩

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainFullTerminalW.actual
end
end ColdStartV13.V0808GainFullTerminalW
