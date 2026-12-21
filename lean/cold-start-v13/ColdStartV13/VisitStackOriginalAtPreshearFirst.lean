import ColdStartV13.VisitStackWholeTreeSmallBudget
import ColdStartV13.VisitStackWholeTreeRootPhysicalRow
import ColdStartV13.VisitStackWholeTreeRealizedLocalRowPair
import ColdStartV13.VisitFullArithmeticCore

namespace ColdStartV13.VisitStackOriginalAtPreshearFirst
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitAncestralStack (rayAt rayPath_rayAt)
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceSlots
open ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitStackAuxiliaryFullChronology (atNode)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient factor)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open ColdStartV13.VisitStackWholeTreePhysicalInverse (Row)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GibbsCurvature
open private preparationBudget from ColdStartV13.VisitFullArithmeticCore
open scoped NNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

private theorem physical_card (p h : ℕ) : size p h≤physicalCount p h := by
  let R : N p h→Fin (physicalCount p h) := fun w=>
    ⟨(pickSlot (h+1) (key w)).val,picked_val_lt (present w)⟩
  have hi : Function.Injective R := fun x y he=>
    key_injective (picked_val_inj (present x) (present y)
      (congrArg (fun t : Fin (physicalCount p h)=>t.val) he))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective R hi

/-- The exact complete physical array has at most q⁻¹ coordinates.
Use the native chronological labels directly, without importing the
probability/entropy graph of the independent coarse-tail receiver. -/
private theorem ambient_card {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) :
    (M (s*A) (K/2-1):ℝ)≤(Precision.q A K)⁻¹ := by
  have hcnt := preparationBudget (d:=1) hA hK hdy hcut (by decide)
  have hh := physical_card (s*A) (K/2-1)
  have hk : K/2-1+1=K/2 := by omega
  change size (s*A) (K/2-1)≤(physicalWeights (s*A) (K/2-1+1)).length+1 at hh
  rw [hk] at hh
  have hM : M (s*A) (K/2-1)≤Precision.n A K^K := by
    change (physicalWeights (s*A) (K/2-1+1)).length+1+size (s*A) (K/2-1)+1≤_
    rw [hk]
    dsimp only at hcnt
    omega
  rw [Precision.q,inv_inv]
  exact_mod_cast hM


/-- First original stack estimate on the *already selected* physical
terminal chart and its genuine preshear. The true original root and
each visited local row are brought to one full scaled inverse; no
probability law, fitted center or conditional source is chosen anew. -/
theorem actual (D : Data d) (g₁ g₂ : ℝ) :
    let h := D.H-1
    let m := M D.p h
    let S := State d m
    ∀ (C : S≃S) (E₀ : B D.p h d≃B D.p h d)
      (_hChart : C=native (E₀.trans (shearPack (1/2)))),
    (∀x : S,(C x).1=rootReadout D.frame g₁ g₂ 1 (draw g₁ g₂ (pack D.p h d x))) →
    (∀x : S,(C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x)) →
    (∀x : S,∀w : N D.p h,
      (peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
        actualLocalReadout D.frame g₁ g₂ w.val zeroGain (draw g₁ g₂ (pack D.p h d x))) →
    let C₀ := native E₀
    let r := physicalRadius D.q (p:=D.p) (h:=h)
    let hr := fun k=>(bounds D.frame k).1.ne'
    let A := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
    let G := (A.symm.toEquiv.trans C₀).trans A.toEquiv
    (∀x,(C₀ x).1=x.1) ∧
    (∀ y : S,‖fderiv ℝ (fun z : S=>(C₀ (A.symm z)).2-(A.symm z).2) y‖≤
      528482304*D.q⁻¹^12*D.a) ∧ LipschitzWith 2 G.symm := by
  intro h m S C E₀ hChart hY hZ hRows
  have hh : h≤D.k := by
    have hD : D.H≤D.k := Nat.div_le_self _ _
    exact (Nat.sub_le D.H 1).trans hD
  let C₀ := native E₀
  have hPos (y : S) : (C₀ y).1=y.1 := by
    let j := slot (p:=D.p) (h:=h) none
    have hFactor : C y=shearAmbient (p:=D.p) (h:=h) (d:=d) (1/2) (C₀ y) := by
      rw [hChart]
      exact congrFun (factor E₀ (1/2)) y
    have hr : peek j (C y)=peek j (C₀ y) := by
      change readBlock j (C y).2=readBlock j (C₀ y).2
      calc
        _=readBlock j (shearAmbient (p:=D.p) (h:=h) (d:=d) (1/2) (C₀ y)).2 :=
          congrArg (fun z : S=>readBlock j z.2) hFactor
        _=_ := rfl
    have hy : (C y).1=(C₀ y).1+(1/2:ℝ) • peek j (C₀ y) :=
      congrArg (fun z : S=>z.1) hFactor
    have hy' : (C y).1=y.1+(1/2:ℝ) • peek j (C₀ y) := by
      calc
        _=y.1+(1/2:ℝ) • peek j (C y) := hZ y
        _=_ := by rw [hr]
    exact add_right_cancel (hy.symm.trans hy')
  let ν := gibbs (scaledPotential D.U D.a)
  let : IsProbabilityMeasure ν := gibbs_probability
    (scaled_integrable D.pars.1 (gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le D.hk)) D.hsc D.hU.continuous D.x₀ D.hmode))
  have hA : 90≤D.A := by have ha := D.hA; omega
  let r := physicalRadius D.q (p:=D.p) (h:=h)
  let T : NNReal := ⟨264241152*D.q⁻¹^11*D.a,by
    have hq : 0<D.q := D.frame.q_pos
    have ha : 0<D.a := D.pars.1
    positivity⟩
  have hRoot : Nonempty (Row C₀ r (slot none) T) :=
    VisitStackWholeTreeRootPhysicalRow.actual hA D.k16 rfl D.cut
      D.hk D.hsc D.hU D.hlip D.x₀ D.hmode ν g₁ g₂ E₀ C hChart hY hZ
  have hLocal (w : N D.p h) :
      Nonempty (Row C₀ r (slot (some (.inl w))) T) ∧
      Nonempty (Row C₀ r (slot (some (.inr w))) T) := by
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
    have hr : ∀x : S,
        (peek (slot (some (.inl (atNode i hi l hl)))) (C x),peek (slot (some (.inr (atNode i hi l hl)))) (C x))=
      actualLocalReadout D.frame g₁ g₂ (atNode i hi l hl).val zeroGain
        (draw g₁ g₂ (pack D.p h d x)) := by simpa only [hw] using fun x=>hRows x w
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hw₁,hw₂⟩ :=
      VisitStackWholeTreeRealizedLocalRowPair.actual hA D.k16 rfl D.cut
        D.hk D.hsc D.hU D.hlip D.x₀ D.hmode i i hi l hd (hd.trans hh)
        g₁ g₂ (1/2) zeroGain E₀ C hChart hr
    rw [←hw]
    exact ⟨hw₁,hw₂⟩
  have hBank (j : Ix D.p h) : Nonempty (Row C₀ r (slot j) T) := by
    cases j with
    | none => exact hRoot
    | some j =>
      cases j with
      | inl w => exact (hLocal w).1
      | inr w => exact (hLocal w).2
  have hCard : (m:ℝ)≤D.q⁻¹ := ambient_card hA D.k16 rfl D.cut
  let hr : ∀ k : Fin m,r k≠0 := fun k=>(bounds D.frame k).1.ne'
  let active := fun k : Fin m=>∃i : Ix D.p h,slot i=k
  have hR (k : Fin m) : |r k|≤1 := by
    rw [abs_of_pos (bounds D.frame k).1]
    exact (bounds D.frame k).2
  have hBudget := VisitStackWholeTreeSmallBudget.actual (m:=m) hA D.k16 rfl D.cut hCard
  have hTcoerce : (T:ℝ)=264241152*(Precision.q D.A D.k)⁻¹^11*Precision.a D.A D.k := rfl
  have hCoef : ((((m:NNReal)+1)*T):ℝ)=
      ((m:ℝ)+1)*(264241152*(Precision.q D.A D.k)⁻¹^11*Precision.a D.A D.k) := by
    exact congrArg₂ (fun x z : ℝ=>(x+1)*z) (NNReal.coe_natCast m) hTcoerce
  have hHalf : ((((m:NNReal)+1)*T):ℝ)≤1/2 := by
    rw [hCoef]
    exact hBudget.2.trans (by norm_num : (1:ℝ)/4≤1/2)
  have hSet (k : Fin m) (hk : active k) : Nonempty (Row C₀ r k T) := by
    obtain ⟨i,rfl⟩ := hk
    exact hBank i
  have hOff (k : Fin m) (hk : ¬active k) :
      ∀y : S,readBlock k (C₀ y).2=readBlock k y.2 :=
    VisitStackWholeTreeSlotCharts.off E₀ k (fun i hi=>hk ⟨i,hi⟩)
  obtain ⟨hF,hG⟩ := VisitStackWholeTreePhysicalInverse.actual C₀ hPos r hr hR active hHalf hSet hOff
  refine ⟨hPos,fun y=>(hF y).trans ?_,hG⟩
  change ((((m:NNReal)+1)*T):ℝ)≤528482304*(Precision.q D.A D.k)⁻¹^12*Precision.a D.A D.k
  rw [hCoef]
  exact hBudget.1

end
end ColdStartV13.VisitStackOriginalAtPreshearFirst
#print axioms ColdStartV13.VisitStackOriginalAtPreshearFirst.actual
