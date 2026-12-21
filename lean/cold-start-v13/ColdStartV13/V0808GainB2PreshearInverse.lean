import ColdStartV13.V0808GainB2PreshearStamps

/-! The weighted inverse of the literal complete E₀. A true native
row is priced on its exact scaled input and unscaled output before
ambient summation. There is no fitted inverse or uncontrolled chart
Lipschitz premise. -/
namespace ColdStartV13.V0808GainB2PreshearInverse.MixedPrice
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackScheduledRoutedBudget
open ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope (budget)
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Keep the actual O(q⁻¹¹ a) smallness rather than prematurely
replacing it by a quarter, so a whole tree of rows may be added. -/
theorem actual {A K s n : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s)
    (hCut : A^2≤K) (hn : n≤K) (R : Radii n) (P : Program E n)
    (hw : weightsOk (scaled R P)) (hs : smallBlocks (budget A K hK) (scaled R P))
    (hm : mixedBlocks (budget A K hK) R P) :
    let B : NNReal := ⟨264241152*(Precision.q A K)⁻¹^11*Precision.a A K,by
      have hq : 0<Precision.q A K := Precision.q_pos (by omega)
      have ha : 0<Precision.a A K := Precision.a_pos (by omega)
      positivity⟩
    LipschitzWith B (mixedDisp R P) := by
  intro B
  let Q := budget A K hK
  let T : NNReal := Q*(2*(2+2*(K:NNReal)))
  have hBound : (T:ℝ)≤1/4 ∧ (T:ℝ)≤(B:ℝ) := by
    have hTval : (T:ℝ)=(Q:ℝ)*(2*(2+2*(K:ℝ))) := by
      simp only [T,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,NNReal.coe_natCast]
    rw [hTval]
    exact (actual_budget hA hK hdy hCut hn).2
  have hT : T≤1 := NNReal.coe_le_coe.mp (hBound.1.trans (by norm_num))
  have hQT : Q≤T := by
    change Q≤Q*(2*(2+2*(K:NNReal)))
    have hZ : 1≤2*(2+2*(K:NNReal)) := by
      exact_mod_cast (show (1:ℝ)≤2*(2+2*(K:ℝ)) by
        linarith [show (0:ℝ)≤K by positivity])
    exact le_mul_of_one_le_right zero_le hZ
  have hd := uniform_mixed R P hn hw hs hm hT hQT (le_refl T)
  exact hd.weaken (NNReal.coe_le_coe.mp hBound.2)

end
end ColdStartV13.V0808GainB2PreshearInverse.MixedPrice
#print axioms ColdStartV13.V0808GainB2PreshearInverse.MixedPrice.actual

namespace ColdStartV13.V0808GainB2PreshearInverse.SmallBudget
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
noncomputable section

/-- The radius-normalized per-row perturbation remains small on an
entire tagged tree. The extra O(q⁻¹) multiplicity is absorbed using
a=q^A and the original A≥90, never a reciprocal minimum radius. -/
theorem actual {A K s m : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K) :
    let q₀ := Precision.q A K
    let a := Precision.a A K
    let B := 264241152*q₀⁻¹^11*a
    (m:ℝ)≤q₀⁻¹→ ((m:ℝ)+1)*B≤528482304*q₀⁻¹^12*a ∧ ((m:ℝ)+1)*B≤1/4 := by
  intro q₀ a B hm
  have hq : 0<q₀ := (scheduled_row_inputs hA hK hdy hCut).2.1
  have hq' : q₀≤1/2 := (scheduled_row_inputs hA hK hdy hCut).2.2.1
  have hi : 1≤q₀⁻¹ := (one_le_inv₀ hq).2 (hq'.trans (by norm_num))
  have ha : 0<a := Precision.a_pos (by omega)
  have hB : 0≤B := by dsimp only [B];positivity
  have hM : (m:ℝ)+1≤2*q₀⁻¹ := by linarith only [hm,hi]
  have hPrice : ((m:ℝ)+1)*B≤528482304*q₀⁻¹^12*a :=
    (mul_le_mul_of_nonneg_right hM hB).trans_eq (by dsimp only [B];ring)
  refine ⟨hPrice,hPrice.trans ?_⟩
  have hPow : a≤q₀^90 := by
    change q₀^A≤q₀^90
    exact pow_le_pow_of_le_one hq.le (hq'.trans (by norm_num)) hA
  calc
    _ ≤ 528482304*q₀⁻¹^12*q₀^90 := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = 528482304*q₀^78 := by
      rw [inv_pow,show 90=12+78 by norm_num,pow_add]
      field_simp
    _ ≤ 528482304*(1/2:ℝ)^78 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hq' 78) (by norm_num)
    _ ≤ (1/4:ℝ) := by norm_num

end
end ColdStartV13.V0808GainB2PreshearInverse.SmallBudget
#print axioms ColdStartV13.V0808GainB2PreshearInverse.SmallBudget.actual

namespace ColdStartV13.V0808GainB2PreshearInverse.PhysicalRow
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackScaledPath
open ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope (scalePair)
open ColdStartV13.V0808GainB2SelectedScheduledRead (native native_readout chart_eq_full scale_selected)
open ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackDisplacement
open ColdStartV13.VisitNativeChronologicalBridge ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.V0808GainB2WholePreshearActual.WholeChartSlope (select_norm)
open scoped NNReal
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "A" => Array X n
local notation "S" => State d m

/-- Exact weighted-input, unscaled-output tested displacement of a
true physical row: the minimum-radius inverse cancels before taking
a norm. The full-tree row is checked pointwise against its chronology. -/
theorem row_lip (r : Slots m n) (hr : r.rows.Nodup) (R : Radii n) (P : Program X n)
    (e : X×A≃X×A) (he : ∀u,(e u).1=u.1) (hE : ∀u,(e u).2=observedArray P u)
    (C : S≃S) (i : Idx n) (hRow : ∀y,readBlock (label r i) (C y).2=
      readBlock (label r i) (fullFor r hr e y).2)
    (s : Fin m→ℝ) (hs : ∀k,s k≠0) (hMatch : ∀i,s (label r i)=relativeRadius R i)
    {B : NNReal} (hB : LipschitzWith B (mixedDisp R P)) :
    LipschitzWith B (fun v : S=>
      let q := (v.1,(scale s hs).symm v.2)
      readBlock (label r i) ((C q).2-q.2)) := by
  let Q : S→L[ℝ]Tape X n := (packCLM n).comp (selectPair r)
  let G : Tape X n→L[ℝ]X :=
    (VisitStackArrayRows.read i).comp ((ContinuousLinearMap.snd ℝ X A).comp (splitCLM n))
  have hQ : ‖Q‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (packCLM_norm_le n) (select_norm r) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hRead : ‖(VisitStackArrayRows.read i : A→L[ℝ]X)‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact read_le i v
  have hG : ‖G‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hRead ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ X A) (splitCLM_norm_le n)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hEq : (fun v : S=>let q := (v.1,(scale s hs).symm v.2)
      readBlock (label r i) ((C q).2-q.2))=G ∘ mixedDisp R P ∘ Q := by
    funext v
    let q : S := (v.1,(scale s hs).symm v.2)
    let a := selectArray r q.2
    have hSq : selectPair r v=scalePair R (q.1,a) := by
      rw [select_pair]
      change (v.1,selectArray r v.2)=(v.1,forward R (selectArray r ((scale s hs).symm v.2)))
      refine Prod.ext rfl ?_
      rw [←scale_selected r R s hs hMatch,ContinuousLinearEquiv.apply_symm_apply]
    have hp : Q v=scaleTape R (pack q.1 a) := by
      change packCLM n (selectPair r v)=_
      rw [hSq,packCLM_apply]
      change pack q.1 (forward R a)=scaleTape R (pack q.1 a)
      exact pack_forward R q.1 a
    have hD : (fullFor r hr e q).2=q.2+fillArray r (observedArray P (q.1,a)-a) := by
      change (fullFor r hr e (q.1,q.2)).2=q.2+fillArray r (observedArray P (q.1,a)-a)
      rw [full_array r hr e he q.1 q.2,hE]
    have hDiff : G (VisitStackDisplacement.displacement (VisitStackScaledPath.chart P) (pack q.1 a))=
        VisitStackArrayRows.read i (observedArray P (q.1,a)-a) := by
      change VisitStackArrayRows.read i ((splitCLM n (VisitStackDisplacement.displacement
        (VisitStackScaledPath.chart P) (pack q.1 a))).2)=_
      unfold VisitStackDisplacement.displacement
      rw [map_sub]
      change VisitStackArrayRows.read i ((splitCLM n (VisitStackScaledPath.chart P (pack q.1 a))).2-
        (splitCLM n (pack q.1 a)).2)=
          VisitStackArrayRows.read i (unpack (VisitStackScaledPath.chart P (pack q.1 a))-a)
      rw [split_second,split_second,unpack_pack]
    change readBlock (label r i) ((C q).2-q.2)=G (mixedDisp R P (Q v))
    rw [hp,mixed_exact,hDiff]
    rw [map_sub,hRow q,hD,map_add,fill_capture r hr]
    abel
  rw [hEq]
  have hQl : LipschitzWith 1 Q := Q.lipschitzWith.weaken (NNReal.coe_le_coe.mp hQ)
  have hGl : LipschitzWith 1 G := G.lipschitzWith.weaken (NNReal.coe_le_coe.mp hG)
  simpa only [mul_one,one_mul] using hGl.comp (hB.comp hQl)

/-- Pointwise matching to a genuine stamped chronological output
suffices even though its inverse is not the complete-tree inverse. -/
theorem stamped (C : S≃S) (r : Slots m n) (hr : r.rows.Nodup)
    (R : Radii n) (P : Program X n) (e : Tape X n≃Tape X n)
    (he : ∀v,e v=VisitStackScaledPath.chart P v) (i : Idx n)
    (hRow : ∀y,readBlock (label r i) (C y).2=
      readBlock (label r i) (VisitNativeTraceReinsertion.chart r hr e y).2)
    (s : Fin m→ℝ) (hs : ∀k,s k≠0) (hMatch : ∀i,s (label r i)=relativeRadius R i)
    {T : NNReal} (hB : LipschitzWith T (mixedDisp R P)) :
    LipschitzWith T (fun v : S=>
      let q := (v.1,(scale s hs).symm v.2)
      readBlock (label r i) ((C q).2-q.2)) := by
  have hRead (y : X×A) : native e y=(y.1,observedArray P y) :=
    native_readout P e he y.1 y.2
  have hx (y : X×A) : (native e y).1=y.1 := by rw [hRead y]
  have hObs (y : X×A) : (native e y).2=observedArray P y := by rw [hRead y]
  have hRow' (y : S) : readBlock (label r i) (C y).2=
      readBlock (label r i) (fullFor r hr (native e) y).2 := by
    rw [←chart_eq_full r hr e]
    exact hRow y
  exact row_lip r hr R P (native e) hx hObs C i hRow' s hs hMatch hB

end
end ColdStartV13.V0808GainB2PreshearInverse.PhysicalRow
#print axioms ColdStartV13.V0808GainB2PreshearInverse.PhysicalRow.row_lip

namespace ColdStartV13.V0808GainB2PreshearInverse
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitAncestralStack (rayAt rayPath_rayAt)
open ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout rayPath)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N Ix slot key_injective)
open ColdStartV13.V0808GainPhysicalSlots (atNode fullSlots rows_nodup)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native pack fill outside)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitNativeChronologicalBridge (label)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.V0808GainB2WholePreshearActual.ScaledInverse (array_lip)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped NNReal ContDiff
noncomputable section
set_option maxHeartbeats 1150000
variable {d h : ℕ}
local notation "X" => Space d

/-- Original mixed displacement and weighted inverse for this exact
full preshear, using the actual root and local W/G stamps. -/
theorem actual (D : Data d) (height : D.H=h+1)
    (E₀ : B D.p h d≃B D.p h d) :
    let S := State d (M D.p h)
    let E := native E₀
    let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
    let hs := fun k=>(bounds D.frame k).1.ne'
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale sr hs)
    (∀y : S,(E y).1=y.1) →
    (∀y : S,rootReadout D.frame 0 0 1 (draw 0 0 (pack D.p h d y))=
      y.1+(1/2:ℝ) • peek (slot none) (E y)) →
    (∀ (y : S) (w : N D.p h),
      (peek (slot (some (.inl w))) (E y),peek (slot (some (.inr w))) (E y))=
        actualLocalReadout D.frame 0 0 w.val zeroGain (draw 0 0 (pack D.p h d y))) →
    (∀ y : S,‖fderiv ℝ (fun v : S=>(E (L.symm v)).2-(L.symm v).2) y‖≤
      528482304*D.q⁻¹^12*D.a) ∧
    LipschitzWith 2 ((L.symm.toEquiv.trans E).trans L.toEquiv).symm := by
  intro S E sr hs L hPos hRoot hLocal
  let T : NNReal := ⟨264241152*D.q⁻¹^11*D.a,by
    have hq : 0<D.q := D.frame.q_pos
    have ha : 0<D.a := D.pars.1
    positivity⟩
  let g : S→ArraySpace (M D.p h) d := fun v=>(E (L.symm v)).2-(L.symm v).2
  have hA : 90≤D.A := by have := D.hA; omega
  have hH : h≤D.k := by
    have hD : D.H≤D.k := Nat.div_le_self _ _
    omega
  have hRoot' : LipschitzWith T (fun y=>readBlock (slot none) (g y)) := by
    obtain ⟨b,e,_,_,_,hW,hSmall,hMix,he,_,_,hRad,hRow⟩ :=
      V0808GainB2PreshearStamps.root D E hRoot
    let P : Program X 0 := .root (1/2) b
    let r : VisitNativeTraceRead.Slots (M D.p h) 0 := .root (slot none)
    let hr : r.rows.Nodup := List.nodup_singleton _
    have hB := MixedPrice.actual hA D.k16 rfl D.cut (Nat.zero_le D.k) .root P hW hSmall hMix
    exact PhysicalRow.stamped E r hr .root P e he (():Idx 0) hRow sr hs hRad hB
  have hLocal' (w : N D.p h) :
      LipschitzWith T (fun y=>readBlock (slot (some (.inl w))) (g y)) ∧
      LipschitzWith T (fun y=>readBlock (slot (some (.inr w))) (g y)) := by
    let i := w.val.2.1
    let l := rayPath w.val
    have hi : i∈rootIndices D.p := w.property.2
    have hl : l.length<h := by simpa only [l,rayPath,List.length_ofFn] using w.property.1
    have hw : atNode i hi l hl=w := by
      apply key_injective
      change ComparisonTableTree.Frame.nodePath i (rayPath (rayAt i l hl.le))=
        ComparisonTableTree.Frame.nodePath i (rayPath w.val)
      rw [rayPath_rayAt]
    have hPorts (y : S) :
        (peek (slot (some (.inl (atNode i hi l hl)))) (E y),
         peek (slot (some (.inr (atNode i hi l hl)))) (E y))=
          actualLocalReadout D.frame 0 0 (atNode i hi l hl).val zeroGain (draw 0 0 (pack D.p h d y)) := by
      rw [hw]
      exact hLocal y w
    obtain ⟨R,P,e,_,_,_,_,hW,hSmall,hMix,he,_,_,hRad,hRows⟩ :=
      V0808GainB2PreshearStamps.endpoint D E i hi l hl hPorts
    let hh : (i::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let s := fullSlots i hi (i::l) hh
    let hS := rows_nodup i hi (i::l) hh
    have hn : l.length+1≤D.k := by omega
    have hB := MixedPrice.actual hA D.k16 rfl D.cut hn R P hW hSmall hMix
    have hb (j : Bool) : LipschitzWith T (fun y=>readBlock (label s (.inr j)) (g y)) :=
      PhysicalRow.stamped E s hS R P e he (.inr j) (hRows j) sr hs hRad hB
    rw [←hw]
    exact ⟨hb false,hb true⟩
  have hRows (k : Fin (M D.p h)) : LipschitzWith T (fun y=>readBlock k (g y)) := by
    by_cases hk : ∃ i : Ix D.p h,slot i=k
    · obtain ⟨j,rfl⟩ := hk
      cases j with
      | none => exact hRoot'
      | some a =>
        cases a with
        | inl w => exact (hLocal' w).1
        | inr w => exact (hLocal' w).2
    · have hOff (y : S) : readBlock k (E y).2=readBlock k y.2 := by
        change peek k (y+fill D.p h d (E₀ (pack D.p h d y)-pack D.p h d y))=peek k y
        rw [map_add,outside k (fun j hj=>hk ⟨j,hj⟩),add_zero]
      have hZero : (fun y=>readBlock k (g y))=fun _ : S=>(0:X) := by
        funext y
        change readBlock k ((E (L.symm y)).2-(L.symm y).2)=0
        rw [map_sub,hOff,sub_self]
      rw [hZero]
      exact (LipschitzWith.const (0:X)).weaken zero_le
  have hCard : (M D.p h:ℝ)≤D.q⁻¹ := by
    rw [show h=D.H-1 by omega]
    exact V0808GainFullCount.actual D
  have hBudget := SmallBudget.actual hA D.k16 rfl D.cut hCard
  have hCoef : (((((M D.p h):NNReal)+1)*T):ℝ)=
      ((M D.p h:ℝ)+1)*(264241152*D.q⁻¹^11*D.a) := by
    exact congrArg₂ (fun x z : ℝ=>(x+1)*z) (NNReal.coe_natCast (M D.p h)) rfl
  have hHalf : (((((M D.p h):NNReal)+1)*T):ℝ)≤1/2 := by
    rw [hCoef]
    exact hBudget.2.trans (by norm_num : (1:ℝ)/4≤1/2)
  have hRad (k : Fin (M D.p h)) : |sr k|≤1 := by
    rw [abs_of_pos (bounds D.frame k).1]
    exact (bounds D.frame k).2
  refine ⟨?_,V0808GainB2WholePreshearActual.ScaledInverse.actual E hPos sr hs hRad hHalf hRows⟩
  intro y
  change ‖fderiv ℝ g y‖≤_
  have hh := norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=y) (array_lip g hRows)
  have hPlain : (((((M D.p h):NNReal)+1)*T):ℝ)≤528482304*D.q⁻¹^12*D.a := by
    calc
      _=((M D.p h:ℝ)+1)*(264241152*D.q⁻¹^11*D.a) := hCoef
      _≤_ := hBudget.1
  exact hh.trans hPlain

/-- The same E₀ chosen by the verified actual complete geometry now
carries its certified weighted inverse and first displacement bill. -/
theorem complete (D : Data d) (h : ℕ) (height : D.H=h+1) :
    ∃ E₀ : B D.p h d≃B D.p h d,
      let S := State d (M D.p h)
      let E := native E₀
      let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
      let hs := fun k=>(bounds D.frame k).1.ne'
      let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale sr hs)
      ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      (∀ y : S,(E y).1=y.1) ∧
      (∀ y : S,rootReadout D.frame 0 0 1 (draw 0 0 (pack D.p h d y))=
        y.1+(1/2:ℝ) • peek (slot none) (E y)) ∧
      (∀ (y : S) (w : N D.p h),
        (peek (slot (some (.inl w))) (E y),peek (slot (some (.inr w))) (E y))=
          actualLocalReadout D.frame 0 0 w.val zeroGain (draw 0 0 (pack D.p h d y))) ∧
      (∀ y : S,‖fderiv ℝ (fun v : S=>(E (L.symm v)).2-(L.symm v).2) y‖≤
        528482304*D.q⁻¹^12*D.a) ∧
      LipschitzWith 2 ((L.symm.toEquiv.trans E).trans L.toEquiv).symm := by
  obtain ⟨E₀,hE,hI,hPos,hRoot,hLocal⟩ := V0808GainB2PreshearStamps.complete D h
  obtain ⟨hD,hInv⟩ := actual D height E₀ hPos hRoot hLocal
  exact ⟨E₀,hE,hI,hPos,hRoot,hLocal,hD,hInv⟩

#print axioms actual
#print axioms complete
#assert_standard_axioms ColdStartV13.V0808GainB2PreshearInverse.PhysicalRow.stamped
#assert_standard_axioms ColdStartV13.V0808GainB2PreshearInverse.actual
#assert_standard_axioms ColdStartV13.V0808GainB2PreshearInverse.complete
end
end ColdStartV13.V0808GainB2PreshearInverse
