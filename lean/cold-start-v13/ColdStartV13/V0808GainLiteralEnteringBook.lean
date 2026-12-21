import ColdStartV13.V0808GainLiteralEntering
import ColdStartV13.V0808GainLiteralLocalBookK
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainLiteralLocalAddress
import ColdStartV13.V0808GainLiteralLocalK
import ColdStartV13.VisitCoefficientSourceAddresses

/-! Positive entering paths end at the literal predecessor output
boxNode (outIndex k). The empty prefix is the original root case,
not a zero-gain new pair or a terminal substitute. -/
namespace ColdStartV13.V0808GainLiteralEnteringBook
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree (radius radius_bounds radius_output)
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.ComparisonPhysicalDraws (Input comparisonW comparisonG)
open ColdStartV13.VisitAncestralStack (rawCenter rayAt centerRay_eq_raw rayPath_rayAt)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitShift (radial)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (N M size key key_injective)
open ColdStartV13.V0808GainPhysicalSlots (atNode fullSlots rows_nodup)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total reads)
open ColdStartV13.ClockScheduledPathRenderer (inputs)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitCoefficientSourceAddresses (prefixAddr prefix_at)
open ColdStartV13.VisitActualPathHessianPrice (pathRadius pathRead)
open scoped BigOperators ContDiff ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.V0808GainLiteralEntering (retained predecessor)
open ColdStartV13.V0808GainLiteralLocalK (addPair prefixCoeff observed)

/-- Positive entering path: the same native chart really is the
exact predecessor output at the ordinary grid box. Its last mark is
therefore an original true output mark, not a new grid endpoint. -/
def EnteringMaterial (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ) : Prop :=
  let i := root C w
  ∃ (k : Clock C.p) (L : List (Clock C.p)),
    List.ofFn (branch C H w).2=k::L ∧
    ∃ hh : (i.val::L).length≤h,
    let v := boxNode (outIndex k)
    let r₀ := radius C.q i.val L
    let g := time C.p (C.q^2) v.2.1
    let b := tilt (C.q^2) C.L v.2.2
    let s := fullSlots i.val i.property (i.val::L) hh
    ∃ e : Tape X (L.length+1)≃Tape X (L.length+1),
      E=chart s (rows_nodup i.val i.property (i.val::L) hh) e ∧
      V0808GainRayRowBookWitness.LocalTape (h:=h) C i.val L v e ∧
      (∀ y : State d (M C.p h),(lift (d:=d) c).adjoint y.2=
        observed (addPair (prefixCoeff C.q i.val L) (r₀*g) (r₀*b)) (s.pack y))

theorem actual (C : Data d) (H : C.H=h+1) (w : N C.p h) (hdepth : w.val.1.val≠0)
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice) :
    let S := State d (M C.p h)
    let Y := ArraySpace (Total C.p C.H+1) d
    let j := prefixAddr C (root C w) (branch C H w)
    let r := pathRadius (C.w t u j).d
    let sp := Fin.last (physicalCount C.p h+size C.p h)
    ∃ (E : S≃S) (c : Fin (M C.p h)→ℝ),
      let D := (lift (d:=d) c).adjoint
      EnteringMaterial C H w E c ∧ ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ (∀ y : S,(E y).1=y.1) ∧
      (∀ y : S,peek sp (E y)=peek sp y) ∧
      (∀ (y : S) (a : X),E (y+atom sp a)=E y+atom sp a) ∧
      c sp=0 ∧ r^2=1-(∑ k,(c k)^2) ∧ 0<r ∧ r≤1 ∧
      (∀ (x : X) (y : Y),(E (take H (x,y))).1+D (E (take H (x,y))).2=
        pathRead x (C.w t u j).d (C.obs t u j x) (keep y)) ∧
      ∀ (x z : X) (y : Y) (v : Fin (M C.p h)→ℝ), (∑ k,(v k)^2≤4) →
        ENNReal.ofReal (‖displacement E v (take H (x,y)) z‖^2)≤
          ENNReal.ofReal (C.q⁻¹^100*C.a)*
            weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t u x k y z)) := by
  intro S Y j r sp
  let i := root C w
  let a := branch C H w
  let l := List.ofFn a.2
  have hLen : l.length=w.val.1.val := List.length_ofFn
  have hl : l.length<h := hLen.symm ▸ w.property.1
  have hr : r=radius C.q i.val l := (prefix_at C t u i a 0 0).1
  rcases hL : l with _ | ⟨k,L⟩
  · have hz : l.length=0 := congrArg List.length hL
    exact False.elim (hdepth (hLen.symm.trans hz))
  · have h₀ : L.length<h := by rw [hL,List.length_cons] at hl;omega
    let v := boxNode (outIndex k)
    let g := time C.p (C.q^2) v.2.1
    let b := tilt (C.q^2) C.L v.2.2
    let r₀ := radius C.q i.val L
    let ρ := r₀*radial g b
    have hR : ρ=r := by
      rw [hr,hL]
      change radius C.q i.val L*scale C.p (C.q^2) C.L (outIndex k)=_
      exact radius_output C.frame.q_pos C.frame.q_ceil C.p1 i.val k L
    obtain ⟨e,c,hBook,hAff,hE,hI,hX,hsp,hTrans,hc,hm,hpos,hCenter,hW⟩ :=
      V0808GainLiteralLocalBookK.actual C H i.val i.property L h₀ v
    let hs : (i.val::L).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using h₀
    let E : S≃S := chart (fullSlots i.val i.property (i.val::L) hs) (rows_nodup i.val i.property (i.val::L) hs) e
    have hOne : r≤1 := hr ▸ (radius_bounds C.frame.q_pos C.frame.q_ceil i.val l).2
    have hMat : EnteringMaterial C H w E c := ⟨k,L,hL,hs,e,rfl,hBook,hAff⟩
    refine ⟨E,c,hMat,hE,hI,hX,hsp,hTrans,hc,hR ▸ hm,hR ▸ hpos,hOne,?_,
      fun x z y a ha=>hW ht u x z y a ha⟩
    intro x y
    let raw := take H (x,y)
    let z := draw 0 0 (pack C.p h d raw)
    let O := actualLocalReadout C.frame 0 0 (rayAt i.val L h₀.le) v z
    have hK : (E raw).1+(lift (d:=d) c).adjoint (E raw).2=
        rawCenter C.frame 0 0 i.val L z+(r₀*g) • O.1+(r₀*b) • O.2 := hCenter 0 0 raw
    have hN : rawCenter C.frame 0 0 i.val L z+(r₀*g) • O.1+(r₀*b) • O.2=
        rawCenter C.frame 0 0 i.val (k::L) z := predecessor C i.val k L h₀.le 0 0 z
    have hA : pathRead x (C.w t u j).d (C.obs t u j x) (keep y)=rawCenter C.frame 0 0 i.val l z :=
      retained C H w t u x y
    rw [hL] at hA
    exact hK.trans (hN.trans hA.symm)

#assert_standard_axioms ColdStartV13.V0808GainLiteralEnteringBook.actual
end
end ColdStartV13.V0808GainLiteralEnteringBook
