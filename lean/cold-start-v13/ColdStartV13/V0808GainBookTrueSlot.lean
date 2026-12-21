import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainGridBookMarkContract
import ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag
import ColdStartV13.VisitStackAuxiliaryBPActualRowView
import ColdStartV13.VisitStackBookAtoms

/-! A literal port from the original Book's tag coordinates to
the stock coefficient-one true-output lag and root coordinate vectors.
This only identifies the already existing marks; no sampled-law
inequality or different reference is introduced. -/
namespace ColdStartV13.V0808GainBookTrueSlot
open ContinuousLinearMap InnerProductSpace MeasureTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ImplicitRowBlockLift (projectBlock_basis)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG rayPath)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.VisitStackPaidRiesz (pairPaid rootPaid)
open ColdStartV13.VisitStackLocalLagLift (mark)
open ColdStartV13.VisitStackBookSourceSmooth (rootLog)
open ColdStartV13.VisitStackPaidLagPacking (root_test)
open ColdStartV13.VisitStackActualGainLag (pairMark)
open ColdStartV13.VisitStackScaledReadRows (takeRead)
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B
local notation "gain" => ColdStartV13.VisitLocalLagTableEnergy.gain

/-- On a true original output slot, the exact gain in the Book
coincides with the original fixed-length lag vector. Only the W and
G vectors, not the center vector, include the inverse radius. -/
theorem pair (C : Data d) {r : ℝ} (hr : 0<r) (term : Bool)
    (θ : X→B≃ᵐB) (y : Y) (Q : B→L[ℝ]ℝ) :
    (∑ b : Option Bool,‖pairPaid r
      (pairMark (gibbs (scaledPotential C.U C.a)) r (gain term C.q) 0 θ y Q) b‖^2)=
    ‖VisitStackAuxiliaryCompactCoefficientLag.rowVec C r term θ y Q‖^2 := by
  let μ := gibbs (scaledPotential C.U C.a)
  let g := pairMark μ r (gain term C.q) 0 θ y Q
  have hG : g=V0808GainGridPairLog.pairMark μ r (gain term C.q) 0 θ y Q := rfl
  rw [show (∑ b : Option Bool,‖pairPaid r g b‖^2)=
      ‖V0808GainGridCompactMark.rowVec C r (gain term C.q) 0 θ y Q‖^2 by
    rw [hG]; exact (V0808GainGridBookMarkContract.norm_slot_sum C r (gain term C.q) 0 θ y Q).symm]
  congr 1
  congr 1
  ext k
  change pairPaid r g k.1 k.2=VisitStackAuxiliaryCompactCoefficientLag.rowScalar C r term θ y Q k
  rw [←V0808GainGridBsrcAlign.paid_coordinate hr.ne']
  have hDir : V0808GainGridBsrcAlign.testDirection r k =
      VisitCoefficientLocalPiolaLift.direction r (basisDir k) :=
    (V0808GainGridBsrcAlign.direction_eq r k).symm
  rw [hDir]
  let v := VisitCoefficientLocalPiolaLift.direction r (basisDir k)
  let L := VisitFreshOutputEnergy.liftMap (fun z : Y=>θ z.1 z.2) y
  let A := (fderiv ℝ (VisitCoefficientLocalNativeLag.logChart C r term θ) y).comp L
  change (A+Q.comp ((ContinuousLinearMap.snd ℝ X B).comp L-ContinuousLinearMap.snd ℝ X B)) v =
    A v+Q ((L v).2-v.2)
  rfl

/-- The very same raw compact point can be read through the full
already-selected chart E (not the smaller prefix chart used to
identify a mark). Consequently the exact ancestor equality survives
the outer fixed-length actual law of the full Book. -/
theorem observed_true {h : ℕ} (C : Data d) (w : N C.p h)
    (g₀ h₀ : ℝ) (θ : X→B≃ᵐB)
    (E : State d (M C.p h)≃State d (M C.p h))
    (F : State d (M C.p h)→ℝ) (z : State d (M C.p h)) :
    ‖V0808GainGridWideMark.mark C w g₀ h₀ (gain true C.q) 0 θ F z‖^2=
    ‖VisitStackAuxiliaryBPActualRowView.localView C w g₀ h₀ E θ true F
      (ColdStartV13.VisitTerminalActualUpperLaw.pack (E z))‖^2 := by
  rw [VisitStackAuxiliaryBPActualRowView.at_chart]
  let Q := ((fderiv ℝ F z).comp
    (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))).comp
    (VisitStackAuxiliaryCompactCoefficientLag.insertPair w)
  let a := draw g₀ h₀ (pack C.p h d z)
  let y := (centerRay C.frame g₀ h₀ w.val a,actualW w.val a,actualG g₀ h₀ w.val a)
  let r := radius C.q w.val.2.1 (rayPath w.val)
  have hr : 0<r := (radius_bounds C.frame.q_pos C.frame.q_ceil w.val.2.1 (rayPath w.val)).1
  change ‖V0808GainGridCompactMark.rowVec C r (gain true C.q) 0 θ y Q‖^2=
    ‖VisitStackAuxiliaryCompactCoefficientLag.rowVec C r true θ y Q‖^2
  rw [V0808GainGridBookMarkContract.norm_slot_sum]
  exact pair C hr true θ y Q

#assert_standard_axioms ColdStartV13.V0808GainBookTrueSlot.pair
#assert_standard_axioms ColdStartV13.V0808GainBookTrueSlot.observed_true
end
end ColdStartV13.V0808GainBookTrueSlot
