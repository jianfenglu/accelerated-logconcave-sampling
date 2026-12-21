import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainLiteralLocalK
import ColdStartV13.VisitStackAuxiliaryCoefficientKeepCenter
import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress
import ColdStartV13.VisitCoefficientSourceAddresses

/-! The scheduled sampled output and finite grid addresses use the same
chronological chart as the native K/W certificate. All identities are on
the original retained array, before integration. -/
namespace ColdStartV13.V0808GainLiteralLocalAddress
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitNativeTraceRead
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

def box (C : Data d) (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice)
    (b : Option (Cube C.p)) : UBox :=
  b.elim (u (root C w) (branch C H w),⟨1,by norm_num⟩,⟨1/2,by norm_num⟩) boxNode

def addr (C : Data d) (H : C.H=h+1) (w : N C.p h) (b : Option (Cube C.p)) : C.Idx :=
  b.elim (output C (root C w) (branch C H w)) (grid C (root C w) (branch C H w))

/-- Exact original entering position and two raw local ports after the
native retained take. No independence or replacement source is used. -/
theorem raw_ports (C : Data d) (H : C.H=h+1) (g₁ g₂ : ℝ) (w : N C.p h)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) :
    let z := draw g₁ g₂ (pack C.p h d (take H (x,y)))
    let a := branch C H w
    let i := (root C w).val
    let l := List.ofFn a.2
    let R := reads C.p C.H d
    (centerRay C.frame g₁ g₂ w.val z,actualW w.val z,actualG g₁ g₂ w.val z)=
      inputs C.frame R i l (x,keep y) := by
  intro z a i l R
  let y' : ArraySpace (Total C.p (h+1)+1) d := (congrArg (fun j=>Total C.p j+1) H) ▸ y
  have hRead :
      (centerRay C.frame g₁ g₂ w.val z,actualW w.val z,actualG g₁ g₂ w.val z)=
        (VisitCoefficientFreshPhysicalCenter.center C.frame x i l y',
          readBlock (noise (port w)).castSucc y', readBlock (active (port w)).castSucc y') :=
    VisitStackAuxiliaryCoefficientKeepCenter.actual C.frame g₁ g₂ x y' w
  have hCenterCast (H₀ : ℕ) (hH₀ : H₀=h+1) (Y : ArraySpace (Total C.p H₀+1) d) :
      VisitCoefficientFreshPhysicalCenter.center C.frame x i l Y =
        VisitCoefficientFreshPhysicalCenter.center C.frame x i l
          ((congrArg (fun j=>Total C.p j+1) hH₀) ▸ Y) := by
    subst H₀
    rfl
  have hC : centerRay C.frame g₁ g₂ w.val z=(inputs C.frame R i l (x,keep y)).1 :=
    (congrArg (fun a : X×X×X=>a.1) hRead).trans (hCenterCast C.H H y).symm
  let j := nodeSlot C (root C w) a
  have hPorts := wide_ports C H w y
  change (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)=
    (readBlock (noise (port w)).castSucc y',readBlock (active (port w)).castSucc y') at hPorts
  have hIdx := (synchronized (d:=d) (root C w) a).choose_spec.2
  have hW : actualW w.val z=(inputs C.frame R i l (x,keep y)).2.1 := by
    change actualW w.val z=R.W (nodePath i l) (keep y)
    rw [show R.W (nodePath i l)=readBlock (noise j) from hIdx.1,keep_block]
    exact (congrArg (fun a : X×X×X=>a.2.1) hRead).trans (congrArg Prod.fst hPorts).symm
  have hG : actualG g₁ g₂ w.val z=(inputs C.frame R i l (x,keep y)).2.2 := by
    change actualG g₁ g₂ w.val z=R.G (nodePath i l) (keep y)
    rw [show R.G (nodePath i l)=readBlock (active j) from hIdx.2,keep_block]
    exact (congrArg (fun a : X×X×X=>a.2.2) hRead).trans (congrArg Prod.snd hPorts).symm
  exact Prod.ext hC (Prod.ext hW hG)

private theorem localW (C : Data d) (H : C.H=h+1) (g₁ g₂ : ℝ) (w : N C.p h)
    (v : UBox) (x : X) (y : ArraySpace (Total C.p C.H+1) d) :
    let z := draw g₁ g₂ (pack C.p h d (take H (x,y)))
    let i := (root C w).val
    let l := List.ofFn (branch C H w).2
    let R := reads C.p C.H d
    (actualLocalReadout C.frame g₁ g₂ w.val v z).1=
      render C.frame R (.localW i l v.1 v.2.1 v.2.2) (x,keep y) := by
  intro z i l R
  have hP := raw_ports C H g₁ g₂ w x y
  have hC := congrArg (fun q : X×X×X=>q.1) hP
  have hW := congrArg (fun q : X×X×X=>q.2.1) hP
  have hG := congrArg (fun q : X×X×X=>q.2.2) hP
  have hForce (b : Cube C.p) :
      actualLocalTableForce C.frame g₁ g₂ w.val b z=force C.frame R i l (x,keep y) b := by
    unfold actualLocalTableForce force
    rw [show centerRay C.frame g₁ g₂ w.val z=(inputs C.frame R i l (x,keep y)).1 from hC,
      show actualW w.val z=(inputs C.frame R i l (x,keep y)).2.1 from hW,
      show actualG g₁ g₂ w.val z=(inputs C.frame R i l (x,keep y)).2.2 from hG]
    rfl
  unfold actualLocalReadout localReadout
  simp only [render,hForce,show actualW w.val z=(inputs C.frame R i l (x,keep y)).2.1 from hW]
  rfl

/-- Literal scheduled K value for the sampled output and finite grid. -/
theorem retained (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (t : ℝ) (u : C.ClockChoice) (b : Option (Cube C.p))
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) :
    let z := draw 0 0 (pack C.p h d (take H (x,y)))
    let i := root C w
    let a := branch C H w
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let v := box C H w u b
    let j := addr C H w b
    let O := actualLocalReadout C.frame 0 0 w.val v z
    pathRead x (C.w t u j).d (C.obs t u j x) (keep y)=
      centerRay C.frame 0 0 w.val z+(r*time C.p (C.q^2) v.2.1) • O.1+
        (r*tilt (C.q^2) C.L v.2.2) • O.2 := by
  intro z i a l r v j O
  let R := reads C.p C.H d
  let I := inputs C.frame R i.val l (x,keep y)
  have hP : (centerRay C.frame 0 0 w.val z,actualW w.val z,actualG 0 0 w.val z)=I :=
    raw_ports C H 0 0 w x y
  have hC := congrArg (fun q : X×X×X=>q.1) hP
  have hW := congrArg (fun q : X×X×X=>q.2.1) hP
  have hG := congrArg (fun q : X×X×X=>q.2.2) hP
  cases b with
  | none =>
    change pathRead x (C.w t u (output C i a)).d (C.obs t u (output C i a) x) (keep y)=
      centerRay C.frame 0 0 w.val z+(r*time C.p (C.q^2) 1) • O.1+
        (r*tilt (C.q^2) C.L (1/2)) • O.2
    rw [time_one,show tilt (C.q^2) C.L (1/2)=0 by simp only [tilt,sub_self,mul_zero],
      mul_zero,zero_smul,add_zero,show centerRay C.frame 0 0 w.val z=I.1 from hC]
    have hO : O.1=render C.frame R (.localW i.val l (u i a) 1 (1/2)) (x,keep y) :=
      localW C H 0 0 w v x y
    rw [hO]
    exact (output_at C t u i a x (keep y)).2
  | some k =>
    refine (grid_at C t u i a k x (keep y)).2.trans ?_
    change C.frame.localSolve r _ _ I.1 I.2.1 I.2.2 k=_
    rw [←(show centerRay C.frame 0 0 w.val z=I.1 from hC),
      ←(show actualW w.val z=I.2.1 from hW),←(show actualG 0 0 w.val z=I.2.2 from hG)]
    exact actualLocalReadout_node C.frame 0 0 w.val k z

theorem actual (C : Data d) (H : C.H=h+1) (w : N C.p h)
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice) (b : Option (Cube C.p)) :
    let S := State d (M C.p h)
    let Y := ArraySpace (Total C.p C.H+1) d
    let j := addr C H w b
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
  obtain ⟨e,c,hE,hI,hX,hsp,hTrans,hc,hm,hpos,hCenter,hW⟩ :=
    V0808GainLiteralLocalK.actual C H i.val i.property l hl v
  let hh : (i.val::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
  let E : S≃S := chart (fullSlots i.val i.property (i.val::l) hh) (rows_nodup i.val i.property (i.val::l) hh) e
  have hrOne : r≤1 := Real.sqrt_le_one.mpr
    (sub_le_self _ (Finset.sum_nonneg (fun k _=>sq_nonneg ((C.w t u j).d k))))
  refine ⟨E,c,hE,hI,hX,hsp,hTrans,hc,hρ ▸ hm,hρ ▸ hpos,hrOne,?_,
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

#print axioms raw_ports
#assert_standard_axioms ColdStartV13.V0808GainLiteralLocalAddress.raw_ports
#print axioms retained
#assert_standard_axioms ColdStartV13.V0808GainLiteralLocalAddress.retained
#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainLiteralLocalAddress.actual
end
end ColdStartV13.V0808GainLiteralLocalAddress
