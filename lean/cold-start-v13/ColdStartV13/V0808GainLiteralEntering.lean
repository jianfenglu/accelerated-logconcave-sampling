import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainLiteralLocalAddress
import ColdStartV13.V0808GainLiteralLocalK
import ColdStartV13.VisitCoefficientSourceAddresses

/-! Positive entering paths end at the literal predecessor output
boxNode (outIndex k). The empty prefix is the original root case,
not a zero-gain new pair or a terminal substitute. -/
namespace ColdStartV13.V0808GainLiteralEntering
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

/-- Unchanged original physical-coordinate center at an entering
address, before chart construction or integration. -/
theorem retained (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (t : ℝ) (u : C.ClockChoice) (x : X) (y : ArraySpace (Total C.p C.H+1) d) :
    let z := draw 0 0 (pack C.p h d (take H (x,y)))
    let i := root C w
    let a := branch C H w
    let l := List.ofFn a.2
    let j := prefixAddr C i a
    pathRead x (C.w t u j).d (C.obs t u j x) (keep y)=rawCenter C.frame 0 0 i.val l z := by
  intro z i a l j
  have hl : l.length<h := by
    change (List.ofFn a.2).length<h
    rw [List.length_ofFn]
    exact w.property.1
  have hw : atNode i.val i.property l hl=w := by
    apply key_injective
    change nodePath i.val (rayPath (rayAt i.val l hl.le))=key w
    rw [rayPath_rayAt]
    exact VisitStackAuxiliaryCoefficientNodeAddress.label C H w
  have hPort : centerRay C.frame 0 0 w.val z=(inputs C.frame (reads C.p C.H d) i.val l (x,keep y)).1 :=
    congrArg (fun a : X×X×X=>a.1) (V0808GainLiteralLocalAddress.raw_ports C H 0 0 w x y)
  have hK : centerRay C.frame 0 0 w.val z=rawCenter C.frame 0 0 i.val l z :=
    (congrArg (fun a : N C.p h=>centerRay C.frame 0 0 a.val z) hw).symm.trans
      (centerRay_eq_raw C.frame 0 0 i.val l hl.le z)
  exact (prefix_at C t u i a x (keep y)).2.trans (hPort.symm.trans hK)

/-- The actual predecessor output recombines to the next original
entering center, with its true scale and physical W/G pair. -/
theorem predecessor (C : Data d) (i k : Clock C.p) (L : List (Clock C.p))
    (hL : L.length≤h) (g₁ g₂ : ℝ) (z : Input C.p (h+1) d) :
    let pRay := rayAt i L hL
    let v := outIndex k
    let r := radius C.q i L
    let O := actualLocalReadout C.frame g₁ g₂ pRay (boxNode v) z
    rawCenter C.frame g₁ g₂ i L z+(r*tAt C.p (C.q^2) v) • O.1+
      (r*θAt C.p (C.q^2) C.L v) • O.2=rawCenter C.frame g₁ g₂ i (k::L) z := by
  intro pRay v r O
  have hp : rayPath pRay=L := rayPath_rayAt i L hL
  have hC : centerRay C.frame g₁ g₂ pRay z=rawCenter C.frame g₁ g₂ i L z :=
    centerRay_eq_raw C.frame g₁ g₂ i L hL z
  have hN := (actualLocalReadout_node C.frame g₁ g₂ pRay v z).symm
  change _=C.frame.localSolve r (radius_bounds C.frame.q_pos C.frame.q_ceil i L).1
    (radius_bounds C.frame.q_pos C.frame.q_ceil i L).2 (rawCenter C.frame g₁ g₂ i L z)
      (comparisonW (nodePath i L) z) (comparisonG g₁ g₂ (nodePath i L) z) v
  simpa only [r,O,hp,hC,actualW,actualG,show pRay.2.1=i from rfl] using hN

theorem actual (C : Data d) (H : C.H=h+1) (w : N C.p h) (hdepth : w.val.1.val≠0)
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice) :
    let S := State d (M C.p h)
    let Y := ArraySpace (Total C.p C.H+1) d
    let j := prefixAddr C (root C w) (branch C H w)
    let r := pathRadius (C.w t u j).d
    let sp := Fin.last (physicalCount C.p h+size C.p h)
    ∃ (E : S≃S) (c : Fin (M C.p h)→ℝ),
      let D := (lift (d:=d) c).adjoint
      ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ (∀ y : S,(E y).1=y.1) ∧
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
    obtain ⟨e,c,hE,hI,hX,hsp,hTrans,hc,hm,hpos,hCenter,hW⟩ :=
      V0808GainLiteralLocalK.actual C H i.val i.property L h₀ v
    let hs : (i.val::L).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using h₀
    let E : S≃S := chart (fullSlots i.val i.property (i.val::L) hs) (rows_nodup i.val i.property (i.val::L) hs) e
    have hOne : r≤1 := hr ▸ (radius_bounds C.frame.q_pos C.frame.q_ceil i.val l).2
    refine ⟨E,c,hE,hI,hX,hsp,hTrans,hc,hR ▸ hm,hR ▸ hpos,hOne,?_,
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

#print axioms retained
#assert_standard_axioms ColdStartV13.V0808GainLiteralEntering.retained
#print axioms predecessor
#assert_standard_axioms ColdStartV13.V0808GainLiteralEntering.predecessor
#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainLiteralEntering.actual
end
end ColdStartV13.V0808GainLiteralEntering
