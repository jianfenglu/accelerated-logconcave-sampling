import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806RawTraceRealization
import ColdStartV13.V0806NativeMarkedTape
import ColdStartV13.V0806SignedLocalField
import ColdStartV13.VisitMeanForceAncestralLiteralChronology
import ColdStartV13.VisitStackWholeTreeRestriction

namespace ColdStartV13.V0806BookPhysicalRead
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitGrid ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackProgramRegularity (observedArray)
open ColdStartV13.VisitStackProgramRoutes (unpack packed_chart_split)
open ColdStartV13.VisitStackProgramLinearRoutes (center_eq Center)
open ColdStartV13.VisitMeanForceLeafDirection (leafCenter)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (slot M)
open ColdStartV13.VisitNativeTraceRead (pack_fill)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackWholeTreeNativeRestriction (pack_draw)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (insertPair)
open ColdStartV13.VisitStackBookLagStep (rawTail)
open ColdStartV13.VisitStackAuxiliaryRawTailRouting (fill_tail)
open ColdStartV13.VisitStackActualGainLag (pairMark)
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open scoped ENNReal BigOperators
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "B" => X×X
local notation "F₀" => Frame p q L X

/-- Every raw chronological trace occurs, even after the original
length's two scalar Gaussian draws have been fixed. This is a
pointwise readout claim, not a change of law. -/
theorem trace_surj (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length≤h) (a b : ℝ) :
    Function.Surjective (fun z : Input p (h+1) d=>rawTrace a b i z l) :=
  V0806RawTraceRealization.trace_surj i hi l hl a b

theorem leaf (i : Clock p) (l : List (Clock p)) (P : Program X l.length) (a b : ℝ)
    (z : Input p (h+1) d) :
    center P (chart P (rawTrace a b i z l))=leafCenter P z.1.1 (unpack (rawTrace a b i z l)) := by
  let v := unpack (rawTrace a b i z l)
  have hT := VisitMeanForceAncestralRead.rawTrace_pack a b i z l
  change _=Center P (z.1.1,observedArray P (z.1.1,v))
  rw [center_eq]
  exact congrArg (center P) ((congrArg (chart P) hT.symm).trans (packed_chart_split P z.1.1 v))

theorem input_pair (i j : Clock p) (l : List (Clock p)) (hl : l.length+1≤h)
    (a b : ℝ) (z : Input p (h+1) d) :
    let w := rayAt i l (Nat.le_of_succ_le hl)
    rawTrace a b i z (j::l)=(rawTrace a b i z l,actualW w z,actualG a b w z) :=
  V0806RawTraceRealization.input_pair i j l hl a b z

/-- The arbitrary-path regularity, fourth moment, geometry and Eulerian
score certificates may be constructed independently yet the full ambient
chart on which they all hold is literally the same. -/
theorem unique_chart (i j : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length+1≤h) (a b : ℝ) (F : Input p (h+1) d→Tape X (l.length+1))
    (e c : Tape X (l.length+1)≃Tape X (l.length+1))
    (he : ∀z,let w := rayAt i l (Nat.le_of_succ_le hl)
      e (rawTrace a b i z l,actualW w z,actualG a b w z)=F z)
    (hc : ∀z,let w := rayAt i l (Nat.le_of_succ_le hl)
      c (rawTrace a b i z l,actualW w z,actualG a b w z)=F z) : e=c :=
  V0806RawTraceRealization.unique_chart i j hi l hl a b F e c he hc

/-- The local factor of a chronological book is the literal force-table
chart on *all* possible fresh inputs, not only on sampled visits. -/
theorem match_last (F : F₀) (i j : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length+1≤h) (u : UBox) (P : Program X l.length) (hP : KnownFibres P)
    (θ : X→B≃ᵐB) (a b : ℝ)
    (hC : ∀z : Input p (h+1) d,leafCenter P z.1.1 (unpack (rawTrace a b i z l))=rawCenter F a b i l z)
    (hFit : ∀z : Input p (h+1) d,
      let w := rayAt i l (Nat.le_of_succ_le hl)
      θ (center P (chart P (rawTrace a b i z l))) (actualW w z,actualG a b w z)=actualLocalReadout F a b w u z) :
    let w := rayAt i l (Nat.le_of_succ_le hl)
    let hr := radius_bounds F.q_pos F.q_ceil w.2.1 (rayPath w)
    ∀x v,θ x v=v+correction F hr.1 hr.2 u x v := by
  intro w hr x v
  obtain ⟨y,hy⟩ := V0806NativeMarkedTape.center_surjective P x
  obtain ⟨c,hc,_,_,_⟩ := chart_equiv P hP
  obtain ⟨z,hz⟩ := trace_surj (d:=d) i hi (j::l) hl a b (c.symm y,v)
  change rawTrace a b i z (j::l)=(c.symm y,v) at hz
  have hz' : (rawTrace a b i z l,(actualW w z,actualG a b w z))=(c.symm y,v) :=
    (input_pair i j l hl a b z).symm.trans hz
  have hp := congrArg (fun y : Tape X l.length×B=>y.1) hz'
  have ht := congrArg (fun y : Tape X l.length×B=>y.2) hz'
  change rawTrace a b i z l=c.symm y at hp
  change (actualW w z,actualG a b w z)=v at ht
  have hX : center P (chart P (rawTrace a b i z l))=x := by
    rw [hp,←hc,c.apply_symm_apply,hy]
  have hx : centerRay F a b w z=x :=
    (centerRay_eq_raw F a b i l (Nat.le_of_succ_le hl) z).trans ((hC z).symm.trans ((leaf i l P a b z).symm.trans hX))
  have hf := hFit z
  change θ (center P (chart P (rawTrace a b i z l))) (actualW w z,actualG a b w z)=_ at hf
  rw [hX,ht] at hf
  exact hf.trans (show actualLocalReadout F a b w u z=v+correction F hr.1 hr.2 u x v from
    calc
      _ = (actualW w z,actualG a b w z)+correction F hr.1 hr.2 u (centerRay F a b w z)
          (actualW w z,actualG a b w z) := rfl
      _ = _ := by rw [hx,ht])

/-- Raw covector restriction, requiring no conditional kernel or special
shape of its position slot. This is the exact raw port in every book. -/
theorem tail (i j : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length+1≤h) (Q : State d (M p h)→L[ℝ]ℝ) :
    let w := atNode i hi l (by omega)
    let r := fullSlots i hi (j::l) hl
    rawTail (Q.comp r.fill)=(Q.comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M p h) d))).comp (insertPair w) := by
  intro w r
  apply ContinuousLinearMap.ext
  intro v
  change Q ((VisitNativeTraceRead.Slots.next (fullSlots i hi l (Nat.le_of_succ_le hl)) _ _).fill
    (0,v))=Q (0,insertPair w v)
  exact congrArg Q (fill_tail (fullSlots i hi l (Nat.le_of_succ_le hl)) _ _ v)

/-- Exact cost of the last radius-paid source in the book's raw
recursive factorization, evaluated on the very same observation. -/
theorem last_cost (C : Data d) (i j : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length+1≤h) (P : Program X l.length) (θ : X→B≃ᵐB)
    (g₁ g₂ a b : ℝ) (E : State d (M C.p h)≃State d (M C.p h)) (f : State d (M C.p h)→ℝ)
    (hC : ∀z : Input C.p (h+1) d,leafCenter P z.1.1 (unpack (rawTrace g₁ g₂ i z l))=rawCenter C.frame g₁ g₂ i l z)
    (y : State d (M C.p h)) :
    let w := atNode i hi l (by omega)
    let r := radius C.q i l
    let S := fullSlots i hi (j::l) hl
    let v := S.pack y
    let K := rawTail ((fderiv ℝ f y).comp S.fill)
    let η := pairMark (gibbs (scaledPotential C.U C.a)) r a b θ (center P (chart P v.1),v.2) K
    ENNReal.ofReal (∑k : Option Bool,‖pairPaid r η k‖^2)=
      V0806SignedLocalObserved.cost C w g₁ g₂ a b E θ f (E y) := by
  intro w r S v K η
  let z := draw g₁ g₂ (VisitTerminalFullArrayPack.pack C.p h d y)
  have hV : v=(rawTrace g₁ g₂ i z l,actualW w.val z,actualG g₁ g₂ w.val z) :=
    (pack_draw i hi (j::l) hl g₁ g₂ y).trans (input_pair i j l hl g₁ g₂ z)
  have hc := (leaf i l P g₁ g₂ z).trans ((hC z).trans (centerRay_eq_raw C.frame g₁ g₂ i l (Nat.le_of_succ_le hl) z).symm)
  have hPoint : (center P (chart P v.1),v.2)=V0806SignedLocalObserved.triple C w g₁ g₂ y := by
    rw [hV]
    exact Prod.ext hc rfl
  unfold V0806SignedLocalObserved.cost
  rw [E.symm_apply_apply,show rayPath w.val=l from rayPath_rayAt i l (Nat.le_of_succ_le hl)]
  dsimp only [η,K]
  rw [hPoint,tail i j hi l hl (fderiv ℝ f y),show radius C.q w.val.2.1 l=r from rfl]

#print axioms unique_chart
#print axioms trace_surj
#print axioms match_last
#print axioms last_cost
end
end ColdStartV13.V0806BookPhysicalRead

#assert_standard_axioms ColdStartV13.V0806BookPhysicalRead.last_cost
