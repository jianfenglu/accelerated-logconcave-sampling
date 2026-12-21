import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainB2OrdinaryPoint
import ColdStartV13.V0808GainB2WholeTableCharge

/-! B2 is coupled to the already selected original compact chart.
The local case recovers the fitted chronological program using the
packed output at every raw point; it does not replace the equivalence.
The ordinary root uses its own original root program even at tau zero. -/
namespace ColdStartV13.V0808GainB2Pointwise
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout actualW actualG rayPath)
open ColdStartV13.VisitLocalReadoutGrowth (UBox)
open ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot Ix)
open ColdStartV13.V0808GainPhysicalSlots (atNode fullSlots rows_nodup)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackScaleConjugacy (Radii scaled)
open ColdStartV13.VisitStackScaledPath (Program weightsOk smallBlocks)
open ColdStartV13.VisitStackProgramRegularity (smooth)
open ColdStartV13.VisitStackPhysicalJetField (smooth_mono nativeRead)
open ColdStartV13.VisitStackNativeLeaves (Realized)
open ColdStartV13.VisitStackNativeReadAddress (routed_eq)
open ColdStartV13.VisitStackMixedScale (mixedBlocks)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitNativeChronologicalBridge (label dArray selectArray relativeRadius)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope (budget)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" => State d

def Certificate (D : Data d) (H : D.H=h+1) (E : S (M D.p h)≃S (M D.p h)) : Prop :=
  ∀ {t : ℝ},t∈Icc 0 (1/2)→∀ (u : D.ClockChoice) (x z : X)
    (y : ArraySpace (Total D.p D.H+1) d) (b : Fin (M D.p h)→ℝ), (∑k,(b k)^2≤4) →
    ∀ {I : Type} [Fintype I] (ε : OrthonormalBasis I ℝ X),
    let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
    let hs := fun k=>(bounds D.frame k).1.ne'
    let raw := take H (x,y)
    let W := fun v : X=>dArray E (E.symm (v,(E raw).2)) (lift b z)-lift b z
    let T := weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t u x k y z))
    ENNReal.ofReal (hsSq ε (fderiv ℝ (fun v=>scale sr hs (W v)) x))≤ENNReal.ofReal (D.q⁻¹^100*D.a)*T

/-- Expose the selected packed equivalence as precisely its native
program without comparing independently existential ambient charts. -/
theorem local_ray (D : Data d) (H : D.H=h+1) (i : Clock D.p) (hi : i∈rootIndices D.p)
    (l : List (Clock D.p)) (hl : l.length<h) (u : UBox) :
    let hh : (i::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let s := fullSlots i hi (i::l) hh
    let hs := rows_nodup i hi (i::l) hh
    let w := atNode i hi l hl
    ∀ (e : Tape X (l.length+1)≃Tape X (l.length+1)),
    let E := VisitNativeTraceReinsertion.chart s hs e
    ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm → (∀ y : S (M D.p h),(E y).1=y.1) →
    (∀ y : S (M D.p h),let z := draw 0 0 (pack D.p h d y)
      s.pack (E y)=(obsTrace D.frame D.p1 0 0 i z l hl.le,actualLocalReadout D.frame 0 0 w.val u z)) →
    Certificate D H E := by
  intro hh s hs w e E heD heI hPos hPack
  have hA : 90≤D.A := by have := D.hA; omega
  have hn : l.length+1≤D.k := hl.trans_le (by
    have hD : D.H≤D.k := Nat.div_le_self _ _
    omega)
  obtain ⟨R,P,hReal,hFib,hSmooth,hUnit,hWeight,hSmall,hMixed,hTag,hTape⟩ :=
    VisitStackOriginalTaggedEndpoint.actual hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip
      D.x₀ D.hmode h i l hl.le u
  have he (a : Tape X (l.length+1)) : e a=VisitStackScaledPath.chart P a := by
    let y : S (M D.p h) := s.fill a
    let z := draw 0 0 (pack D.p h d y)
    have hf : s.pack y=a := DFunLike.congr_fun (pack_fill s hs) a
    have hp : s.pack y=rawTrace 0 0 i z (i::l) :=
      V0808GainPhysicalTaggedRead.pack_draw i hi (i::l) hh 0 0 y
    have hRaw : rawTrace 0 0 i z (i::l)=
        (rawTrace 0 0 i z l,actualW w.val z,actualG 0 0 w.val z) := by
      have ht : rayPath w.val=l := rayPath_rayAt i l hl.le
      change (rawTrace 0 0 i z l,_,_)=_
      rw [actualW,actualG,ht]
      rfl
    have hRead : s.pack (E y)=e (s.pack y) := read_write s hs y _
    let rawLast : Tape X (l.length+1) :=
      (rawTrace 0 0 i z l,actualW w.val z,actualG 0 0 w.val z)
    let obsLast : Tape X (l.length+1) :=
      (obsTrace D.frame D.p1 0 0 i z l hl.le,actualLocalReadout D.frame 0 0 w.val u z)
    have hObserved : s.pack (E y)=obsLast := hPack y
    have hNative : VisitStackScaledPath.chart P rawLast=obsLast := hTape 0 0 z
    have hRawPack : rawLast=a := hRaw.symm.trans (hp.symm.trans hf)
    have hFirst : e a=s.pack (E y) :=
      (congrArg (fun v : Tape X (l.length+1)=>e v) hf.symm).trans hRead.symm
    have hMiddle : e a=VisitStackScaledPath.chart P rawLast :=
      hFirst.trans (hObserved.trans hNative.symm)
    exact hMiddle.trans (congrArg (VisitStackScaledPath.chart P) hRawPack)
  intro t ht choice x z y b hb I iI ε
  have hm := V0808GainB2WholeTableCharge.tagged_radius (k:=i) hi hTag hh
  have hB := V0808GainB2WholeTableCharge.tagged_charge D H i i hi l hh R P hTag hUnit
    ht choice u 0 0 x z y
  exact V0808GainB2OrdinaryPoint.actual D H hn R P (smooth_mono (by norm_num) P hSmooth)
    hReal hUnit hWeight hMixed hSmall s hs e he heD heI hm t choice x z y b hb ε hPos hB

/-- At an ordinary root the coordinate read used in DiscreteH is
independent of the root coefficient tau. The original nontrivial
derivative program remains .root tau f in the B2 estimate. -/
theorem root (D : Data d) (H : D.H=h+1)
    (τ : ℝ) (f : X×X→X) (e : Tape X 0≃Tape X 0) :
    let P : Program X 0 := .root τ f
    let s : Slots (M D.p h) 0 := .root (slot none)
    let hs : s.rows.Nodup := List.nodup_singleton _
    let E := VisitNativeTraceReinsertion.chart s hs e
    (∀ a,e a=VisitStackScaledPath.chart P a) →
    ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm →
    Realized D.frame D.p1 .root P → smooth 3 P →
    weightsOk (scaled .root P) → mixedBlocks (budget D.A D.k D.k16) .root P →
    (∀ y : S (M D.p h),(E y).1=y.1) → Certificate D H E := by
  intro P s hs E he heD heI hReal hSmooth hWeight hMix hPos
  have hSmall : smallBlocks (budget D.A D.k D.k16) (scaled .root P) := hMix
  intro t ht choice x z y b hb I iI ε
  obtain ⟨hScale,hRoot⟩ := V0808GainB2WholeTableCharge.root_charge D H f ht choice 0 0 x z y
  let q := take H (x,y)
  have hRead : nativeRead .root P (x,selectArray s q.2)=
      nativeRead .root (.root (1/2) f) (x,selectArray s q.2) := by
    have hL : nativeRead .root P (x,selectArray s q.2)=(x,(selectArray s q.2 : X)) :=
      routed_eq .root P _ _
    have hR : nativeRead .root (.root (1/2) f) (x,selectArray s q.2)=(x,(selectArray s q.2 : X)) :=
      routed_eq .root (.root (1/2) f) _ _
    exact hL.trans hR.symm
  exact V0808GainB2OrdinaryPoint.actual D H (Nat.zero_le _) .root P
    (smooth_mono (by norm_num) P hSmooth) hReal trivial hWeight hMix hSmall s hs e he heD heI hScale
    t choice x z y b hb ε hPos (fun F hF=>by
      change ENNReal.ofReal (F (nativeRead .root P (x,selectArray s q.2)) z)≤_
      rw [hRead]
      exact hRoot F hF)

end
end ColdStartV13.V0808GainB2Pointwise
#assert_standard_axioms ColdStartV13.V0808GainB2Pointwise.local_ray
#assert_standard_axioms ColdStartV13.V0808GainB2Pointwise.root
#print axioms ColdStartV13.V0808GainB2Pointwise.local_ray
