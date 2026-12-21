import ColdStartV13.V0808GainLiteralLocalAddress
import ColdStartV13.V0808GainLiteralLocalBookK
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainLiteralLocalK
import ColdStartV13.VisitStackAuxiliaryCoefficientKeepCenter
import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress
import ColdStartV13.VisitCoefficientSourceAddresses

/-! The scheduled sampled output and finite grid addresses use the same
chronological chart as the native K/W certificate. All identities are on
the original retained array, before integration. -/
namespace ColdStartV13.V0808GainLiteralLocalBookAddress
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitAncestralStack (rawCenter rayAt centerRay_eq_raw rayPath_rayAt)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth (UBox localReadout)
open ColdStartV13.VisitShift (endpoint radial)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (N M size key key_injective)
open ColdStartV13.V0808GainPhysicalSlots (atNode fullSlots rows_nodup)
open ColdStartV13.VisitStackAuxiliaryCoefficientCenter (port)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch wide_ports)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total reads)
open ColdStartV13.ClockScheduledPathRenderer (render inputs force)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (keep_block)
open ColdStartV13.VisitCoefficientChartAddresses (synchronized)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open ColdStartV13.VisitCoefficientEarlierCenters (noise)
open ColdStartV13.VisitCoefficientPhysicalPath (active)
open ColdStartV13.VisitCoefficientSourceAddresses (output grid grid_at output_at)
open ColdStartV13.VisitActualPathHessianPrice (pathRadius pathRead)
open scoped BigOperators ContDiff ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

open ColdStartV13.V0808GainLiteralLocalAddress (box addr retained)
open ColdStartV13.V0808GainLiteralLocalK (addPair prefixCoeff observed)

/-- The actual already selected E and coefficient c retain their
native chronological tape and its exact physical affine read. -/
def LocalMaterial (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (u : C.ClockChoice) (b : Option (Cube C.p))
    (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) : Prop :=
  let i := root C w
  let l := List.ofFn (branch C H w).2
  let v := box C H w u b
  let r₀ := radius C.q i.val l
  let g := time C.p (C.q^2) v.2.1
  let t := tilt (C.q^2) C.L v.2.2
  let hh : (i.val::l).length≤h := by
    change (List.ofFn (branch C H w).2).length+1≤h
    rw [List.length_ofFn]
    exact w.property.1
  let s := fullSlots i.val i.property (i.val::l) hh
  ∃ e : Tape X (l.length+1)≃Tape X (l.length+1),
    E=chart s (rows_nodup i.val i.property (i.val::l) hh) e ∧
    V0808GainRayRowBookWitness.LocalTape (h:=h) C i.val l v e ∧
    (∀ y : State d (M C.p h),(lift (d:=d) c).adjoint y.2=
      observed (addPair (prefixCoeff C.q i.val l) (r₀*g) (r₀*t)) (s.pack y))

theorem actual (C : Data d) (H : C.H=h+1) (w : N C.p h)
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice) (b : Option (Cube C.p)) :
    let S := State d (M C.p h)
    let Y := ArraySpace (Total C.p C.H+1) d
    let j := addr C H w b
    let r := pathRadius (C.w t u j).d
    let sp := Fin.last (physicalCount C.p h+size C.p h)
    ∃ (E : S≃S) (c : Fin (M C.p h)→ℝ),
      let D := (lift (d:=d) c).adjoint
      LocalMaterial C H w u b E c ∧ ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ (∀ y : S,(E y).1=y.1) ∧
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
  let v := box C H w u b
  let r₀ := radius C.q i.val l
  let g := time C.p (C.q^2) v.2.1
  let aθ := tilt (C.q^2) C.L v.2.2
  let ρ := r₀*radial g aθ
  have hl : l.length<h := by
    change (List.ofFn a.2).length<h
    rw [List.length_ofFn]
    exact w.property.1
  have hw : atNode i.val i.property l hl=w := by
    apply key_injective
    change nodePath i.val (rayPath (rayAt i.val l hl.le))=key w
    rw [rayPath_rayAt]
    exact VisitStackAuxiliaryCoefficientNodeAddress.label C H w
  have hρ : ρ=r := by
    cases b with
    | some k =>
      change r₀*scale C.p (C.q^2) C.L k=pathRadius (C.w t u (grid C i a k)).d
      exact (grid_at C t u i a k 0 0).1.symm
    | none =>
      change r₀*radial (time C.p (C.q^2) 1) (tilt (C.q^2) C.L (1/2))=
        pathRadius (C.w t u (output C i a)).d
      have hR : pathRadius (C.w t u (output C i a)).d=r₀*C.q^2 := (output_at C t u i a 0 0).1
      rw [time_one,show tilt (C.q^2) C.L (1/2)=0 by simp only [tilt,sub_self,mul_zero],hR]
      apply congrArg (fun z : ℝ=>r₀*z)
      have hCoords := out_coords C.p1 i.val (C.q^2) (C.L:ℝ)
      have hCopy := (out_copy C.p1 i.val (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil (C.L:ℝ)).1
      rwa [scale,hCoords.1,hCoords.2] at hCopy
  obtain ⟨e,c,hBook,hAff,hE,hI,hX,hsp,hTrans,hc,hm,hpos,hCenter,hW⟩ :=
    V0808GainLiteralLocalBookK.actual C H i.val i.property l hl v
  let hh : (i.val::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
  let E : S≃S := chart (fullSlots i.val i.property (i.val::l) hh) (rows_nodup i.val i.property (i.val::l) hh) e
  have hrOne : r≤1 := Real.sqrt_le_one.mpr
    (sub_le_self _ (Finset.sum_nonneg (fun k _=>sq_nonneg ((C.w t u j).d k))))
  have hMat : LocalMaterial C H w u b E c := ⟨e,rfl,hBook,hAff⟩
  refine ⟨E,c,hMat,hE,hI,hX,hsp,hTrans,hc,hρ ▸ hm,hρ ▸ hpos,hrOne,?_,
    fun x z y q hq=>hW ht u x z y q hq⟩
  intro x y
  let raw := take H (x,y)
  let z := draw 0 0 (pack C.p h d raw)
  let O := actualLocalReadout C.frame 0 0 w.val v z
  let O' := actualLocalReadout C.frame 0 0 (atNode i.val i.property l hl).val v z
  have hO : O'=O := congrArg (fun w' : N C.p h=>actualLocalReadout C.frame 0 0 w'.val v z) hw
  have hRaw : rawCenter C.frame 0 0 i.val l z=centerRay C.frame 0 0 w.val z :=
    (centerRay_eq_raw C.frame 0 0 i.val l hl.le z).symm.trans
      (congrArg (fun w' : N C.p h=>centerRay C.frame 0 0 w'.val z) hw)
  have hK : (E raw).1+(lift (d:=d) c).adjoint (E raw).2=
      rawCenter C.frame 0 0 i.val l z+(r₀*g) • O'.1+(r₀*aθ) • O'.2 := hCenter 0 0 raw
  rw [hRaw,hO] at hK
  exact hK.trans (retained C H w t u b x y).symm

#print axioms ColdStartV13.V0808GainLiteralLocalAddress.raw_ports
#assert_standard_axioms ColdStartV13.V0808GainLiteralLocalAddress.raw_ports
#print axioms retained
#assert_standard_axioms ColdStartV13.V0808GainLiteralLocalAddress.retained
#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainLiteralLocalBookAddress.actual
end
end ColdStartV13.V0808GainLiteralLocalBookAddress
