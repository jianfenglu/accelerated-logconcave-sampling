import ColdStartV13.V0808GainGridBookNativeLast
import ColdStartV13.V0808GainGridBookMarkedProjection

/-! Exact right-tag identity for every original Marked family; in
particular the one produced by the stock full ambient lag price. -/
namespace ColdStartV13.V0808GainGridBookAnyRight
open MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTriangularTrace (Tape extend)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackBookLagStep (rawTail rawPrefix)
open ColdStartV13.VisitStackPaidLagPacking (appendMarks)
open ColdStartV13.VisitStackLocalReferenceFactor (pairDefect)
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitAncestralStack (rawTrace rawCenter rayPath_rayAt)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.ComparisonPhysicalDraws (Input)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG rayPath)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots atNode rows_nodup)
open ColdStartV13.V0808GainGridCompactMark (insertPair rowVec)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open scoped BigOperators ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B

export V0808GainGridBookMarkedProjection (marked_right marked_left marked_root)

/-- Raw-path transport of the universal original right marks. -/
theorem actual (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (v : Clock C.p) (l : List (Clock C.p)) (hl : l.length<h)
    (R : Radii l.length) (P : Program X l.length) (c : (Tape X l.length)≃(Tape X l.length))
    (j : Fin (l.length+1)→(Tape X l.length)→ℝ)
    (g₀ h₀ g₁ g₂ : ℝ) (θ : X→B≃ᵐB)
    (F : State d (M C.p h)→ℝ)
    (hChron : ∀ z : Input C.p (h+1) d,
      center P (c (rawTrace g₀ h₀ i z l))=rawCenter C.frame g₀ h₀ i l z)
    :
    let μ := gibbs (scaledPotential C.U C.a)
    let w := atNode i hi l hl
    let r := radius C.q i l
    let hr := (ComparisonTableTree.radius_bounds C.frame.q_pos C.frame.q_ceil i l).1
    let s := fullSlots i hi (v::l) (Nat.succ_le_of_lt hl)
    let e := extend c (center P) (fun x=>(θ x).toEquiv)
    let E := chart s (rows_nodup i hi (v::l) (Nat.succ_le_of_lt hl)) e
    let j' := Fin.snoc (fun a (y : (Tape X (l.length+1)))=>j a y.1)
      (fun y=>pairDefect μ r g₁ g₂ (θ (center P y.1)) (center P y.1) y.2)
    ∀ raw : (State d (M C.p h)),
      let y := s.pack (E raw)
      let q := (fderiv ℝ F raw).comp s.fill
      ∀ K : ReadIdx (l.length+1)→X,
      Marked μ (R.append r hr) (.block P (r*g₁) (r*g₂) (fun u=>θ u.1 u.2)) e j' y q K →
      ENNReal.ofReal (∑ b : Option Bool,‖K (Sum.inr b)‖^2)=
        ENNReal.ofReal (‖V0808GainGridWideMark.mark C w g₀ h₀ g₁ g₂ θ F raw‖^2) := by
  intro μ w r hr s e E j' raw y q K hK
  let z := draw g₀ h₀ (pack C.p h d raw)
  let a := (centerRay C.frame g₀ h₀ w.val z,actualW w.val z,actualG g₀ h₀ w.val z)
  let p := ((fderiv ℝ F raw).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))).comp (insertPair w)
  have hRead : (center P y.1,(e.symm y).2)=a :=
    V0808GainGridBookNativeLast.raw_triple C i hi v l hl g₀ h₀ c (center P) θ hChron raw
  have hTail : rawTail q=p :=
    V0808GainGridBookNativeLast.raw_tail C i hi v l hl (fderiv ℝ F raw)
  have hR : radius C.q w.val.2.1 (rayPath w.val)=r := by
    change radius C.q i (rayPath w.val)=radius C.q i l
    rw [show rayPath w.val=l from rayPath_rayAt i l hl.le]
  have hRight (b : Option Bool) : K (Sum.inr b)=
      pairPaid r (VisitStackActualGainLag.pairMark μ r g₁ g₂ θ
        (center P y.1,(e.symm y).2) (rawTail q)) b :=
    marked_right μ hK R P r hr g₁ g₂ c θ (fun u=>θ u.1 u.2) rfl rfl rfl b
  simp_rw [hRight]
  change ENNReal.ofReal (∑ b : Option Bool,
    ‖pairPaid r (VisitStackActualGainLag.pairMark μ r g₁ g₂ θ (center P y.1,(e.symm y).2) (rawTail q)) b‖^2)=
    ENNReal.ofReal (‖rowVec C (radius C.q w.val.2.1 (rayPath w.val)) g₁ g₂ θ a p‖^2)
  have hPair : VisitStackActualGainLag.pairMark μ r g₁ g₂ θ a p=
      V0808GainGridPairLog.pairMark μ r g₁ g₂ θ a p := rfl
  rw [hRead,hTail,hR,hPair]
  exact congrArg ENNReal.ofReal (V0808GainGridBookMarkContract.norm_slot_sum C r g₁ g₂ θ a p).symm

end
end ColdStartV13.V0808GainGridBookAnyRight

#print axioms ColdStartV13.V0808GainGridBookAnyRight.actual
