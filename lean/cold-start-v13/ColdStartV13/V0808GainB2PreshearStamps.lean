import ColdStartV13.V0808GainB2WholeTableCharge
import ColdStartV13.V0808GainPhysicalRootFibre
import ColdStartV13.V0808GainPhysicalTerminalChart

/-! Stamped root and local endpoint rows on the actual complete
preshear. The chart local to a row never supplies the inverse at
which the complete-tree derivative is evaluated. -/
namespace ColdStartV13.V0808GainB2PreshearStamps
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonPhysicalDraws (readBlock comparisonZ)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N Ix slot)
open ColdStartV13.V0808GainPhysicalSlots (atNode fullSlots rows_nodup)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout actualW actualG rayPath)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (pack native)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitNativeChronologicalBridge (label relativeRadius)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitStackScaledPath (Program chart weightsOk smallBlocks)
open ColdStartV13.VisitStackScaleConjugacy (Radii scaled)
open ColdStartV13.VisitStackArrayScale (unitRadii)
open ColdStartV13.VisitStackProgramRegularity (smooth)
open ColdStartV13.VisitStackNativeLeaves (Realized)
open ColdStartV13.VisitStackMixedScale (mixedBlocks)
open ColdStartV13.VisitStackNativeFibreChart (chart_equiv)
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius at_slot)
open ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope (budget)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped ContDiff NNReal ENNReal
noncomputable section
set_option maxHeartbeats 850000
variable {d h : ℕ}
local notation "X" => Space d

/-- Construct the genuine selected full-tree preshear, with both
local port names and the initial port read from the canonical
physical source. This requires no substitute inverse or new
assumption about a selected full chart. -/
theorem complete (D : Data d) (h : ℕ) :
    ∃ E₀ : B D.p h d≃B D.p h d,
      let E := native E₀
      ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      (∀ y : State d (M D.p h),(E y).1=y.1) ∧
      (∀ y : State d (M D.p h), rootReadout D.frame 0 0 1 (draw 0 0 (pack D.p h d y))=
        y.1+(1/2:ℝ) • peek (slot none) (E y)) ∧
      (∀ (y : State d (M D.p h)) (w : N D.p h),
        (peek (slot (some (.inl w))) (E y),peek (slot (some (.inr w))) (E y))=
          actualLocalReadout D.frame 0 0 w.val zeroGain (draw 0 0 (pack D.p h d y))) := by
  have hA : 90≤D.A := by have := D.hA; omega
  obtain ⟨E₀,he,hei,hRead⟩ :=
    V0808GainPhysicalTerminalChart.actual hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode h
  let E : State d (M D.p h)≃State d (M D.p h) := native E₀
  obtain ⟨hE,hI,hNative,_,_⟩ := VisitTerminalFullArrayPack.actual E₀ he hei
  have hPorts (y : State d (M D.p h)) :
      let z := draw 0 0 (pack D.p h d y)
      (E y).1=y.1 ∧
      rootReadout D.frame 0 0 1 z=y.1+(1/2:ℝ) • peek (slot none) (E y) ∧
      ∀ w : N D.p h,(peek (slot (some (.inl w))) (E y),peek (slot (some (.inr w))) (E y))=
        actualLocalReadout D.frame 0 0 w.val zeroGain z := by
    intro z
    obtain ⟨hx,_,hRoot,hLocal⟩ := hRead 0 0 z
    have hSource : E₀ (VisitTerminalAllNodeTape.source 0 0 z)=pack D.p h d (E y) :=
      (congrArg (fun a : B D.p h d=>E₀ a) (realized 0 0 (pack D.p h d y))).trans (hNative y).symm
    rw [hSource] at hx hRoot hLocal
    exact ⟨hx,hRoot,hLocal⟩
  exact ⟨E₀,hE,hI,fun y=>(hPorts y).1,fun y=>(hPorts y).2.1,fun y=>(hPorts y).2.2⟩

/-- The literal complete preshear root read singles out the row of
the true time-1 continuous initial momentum chart. -/
theorem root (D : Data d) (E : State d (M D.p h)≃State d (M D.p h))
    (hRoot : ∀ y : State d (M D.p h), rootReadout D.frame 0 0 1 (draw 0 0 (pack D.p h d y))=
      y.1+(1/2:ℝ) • peek (slot none) (E y)) :
    let r : Slots (M D.p h) 0 := .root (slot none)
    let hr : r.rows.Nodup := List.nodup_singleton _
    ∃ (f : X×X→X) (e : Tape X 0≃Tape X 0),
      let P : Program X 0 := .root (1/2) f
      Realized D.frame D.p1 .root P ∧ smooth 3 P ∧ unitRadii .root ∧
      weightsOk (scaled .root P) ∧ smallBlocks (budget D.A D.k D.k16) (scaled .root P) ∧
      mixedBlocks (budget D.A D.k D.k16) .root P ∧
      (∀v,e v=chart P v) ∧ ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      (∀ j : Idx 0, physicalRadius D.q (label r j)=relativeRadius .root j) ∧
      ∀ y,readBlock (slot none) (E y).2=
        readBlock (slot none) (VisitNativeTraceReinsertion.chart r hr e y).2 := by
  intro r hr
  let τ : ℝ := 1/2
  have ht : τ∈Icc (0:ℝ) (1/2) := by constructor <;> norm_num [τ]
  have hA : 90≤D.A := by have := D.hA;omega
  obtain ⟨b,e,hReal,_,hSmooth,hWeight,hMixed,heD,heI,he,hRead⟩ :=
    V0808GainPhysicalRootFibre.actual (depth:=h) hA D.k16 rfl D.cut
      D.hk D.hsc D.hU D.hlip D.x₀ D.hmode τ ht
  let E₁ := VisitNativeTraceReinsertion.chart r hr e
  refine ⟨b,e,hReal,hSmooth,trivial,hWeight,hMixed,hMixed,he,heD,heI,
    fun _=>at_slot D.q (none : Ix D.p h),?_⟩
  intro y
  let w := draw 0 0 (pack D.p h d y)
  have hz : comparisonZ 0 0 w=(r.pack y).2 :=
    congrArg (fun a : B D.p h d=>a.1.2) (realized 0 0 (pack D.p h d y))
  have hraw := hRead 0 0 w
  change rootReadout D.frame 0 0 (2*τ) w=y.1+τ • (e (y.1,comparisonZ 0 0 w)).2 at hraw
  rw [show 2*τ=1 by norm_num [τ],hz] at hraw
  have hPacked : r.pack (E₁ y)=e (r.pack y) := read_write r hr y _
  have hy := congrArg (fun a : Tape X 0=>a.2) hPacked
  change peek (slot none) (E₁ y)=(e (r.pack y)).2 at hy
  have hh : y.1+(1/2:ℝ) • peek (slot none) (E y)=
      y.1+(1/2:ℝ) • peek (slot none) (E₁ y) := by
    rw [hy]
    exact (hRoot y).symm.trans hraw
  have hs := congrArg ((2:ℝ) • ·) (add_left_cancel hh)
  change peek (slot none) (E y)=peek (slot none) (E₁ y)
  simpa only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using hs

/-- Both actual W/G endpoint rows of the same preshear, with a
realized chronological program, its exact cap and its literal native
radii. Equality is pointwise on all raw full ambient inputs. -/
theorem endpoint (D : Data d) (E : State d (M D.p h)≃State d (M D.p h))
    (i : Clock D.p) (hi : i∈rootIndices D.p) (l : List (Clock D.p)) (hl : l.length<h)
    (hLocal : ∀ y : State d (M D.p h),
      (peek (slot (some (.inl (atNode i hi l hl)))) (E y),
       peek (slot (some (.inr (atNode i hi l hl)))) (E y))=
        actualLocalReadout D.frame 0 0 (atNode i hi l hl).val zeroGain (draw 0 0 (pack D.p h d y))) :
    let hh : (i::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let s := fullSlots i hi (i::l) hh
    let hs := rows_nodup i hi (i::l) hh
    ∃ (R : Radii (l.length+1)) (P : Program X (l.length+1)) (e : Tape X (l.length+1)≃Tape X (l.length+1)),
      TaggedEndpoint (depth:=h) D.frame i l R P ∧ Realized D.frame D.p1 R P ∧ smooth 3 P ∧
      unitRadii R ∧ weightsOk (scaled R P) ∧ smallBlocks (budget D.A D.k D.k16) (scaled R P) ∧
      mixedBlocks (budget D.A D.k D.k16) R P ∧
      (∀v,e v=chart P v) ∧ ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      (∀ j,physicalRadius D.q (label s j)=relativeRadius R j) ∧
      ∀ (j : Bool) y,readBlock (label s (.inr j)) (E y).2=
        readBlock (label s (.inr j)) (VisitNativeTraceReinsertion.chart s hs e y).2 := by
  intro hh s hs
  have hA : 90≤D.A := by have := D.hA;omega
  obtain ⟨R,P,hReal,hFib,hSmooth,hUnit,hWeight,hSmall,hMix,hTag,hTape⟩ :=
    VisitStackOriginalTaggedEndpoint.actual hA D.k16 rfl D.cut
      D.hk D.hsc D.hU D.hlip D.x₀ D.hmode h i l hl.le zeroGain
  obtain ⟨e,he,_,heD,heI⟩ := chart_equiv P hFib
  let w := atNode i hi l hl
  let E₁ := VisitNativeTraceReinsertion.chart s hs e
  refine ⟨R,P,e,hTag,hReal,hSmooth,hUnit,hWeight,hSmall,hMix,he,heD,heI,?_,?_⟩
  · intro k
    exact V0808GainB2WholeTableCharge.tagged_radius (k:=i) hi hTag hh k
  · intro j y
    let z := draw 0 0 (pack D.p h d y)
    have hChron : rawTrace 0 0 i z (i::l)=
        (rawTrace 0 0 i z l,actualW w.val z,actualG 0 0 w.val z) := by
      have hpath : rayPath w.val=l := rayPath_rayAt i l hl.le
      change (rawTrace 0 0 i z l,_,_)=_
      rw [actualW,actualG,hpath];rfl
    have h0 := V0808GainPhysicalTaggedRead.pack_draw i hi (i::l) hh 0 0 y
    have hFit : s.pack (E₁ y)=e (s.pack y) := read_write s hs y _
    have hRead := hFit.trans ((congrArg e (h0.trans hChron)).trans
      ((he _).trans (hTape 0 0 z)))
    have hp := (hLocal y).trans (congrArg (fun a : Tape X (l.length+1)=>a.2) hRead).symm
    cases j
    · exact congrArg (fun a : X×X=>a.1) hp
    · exact congrArg (fun a : X×X=>a.2) hp

#print axioms complete
#print axioms root
#print axioms endpoint
#assert_standard_axioms ColdStartV13.V0808GainB2PreshearStamps.complete
#assert_standard_axioms ColdStartV13.V0808GainB2PreshearStamps.root
#assert_standard_axioms ColdStartV13.V0808GainB2PreshearStamps.endpoint
end
end ColdStartV13.V0808GainB2PreshearStamps
