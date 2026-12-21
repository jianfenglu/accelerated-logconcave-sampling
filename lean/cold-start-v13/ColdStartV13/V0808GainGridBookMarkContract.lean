import ColdStartV13.V0808GainGridWideMark

/-! Endpoint descriptor for the genuine marked Book projection.
Only the existing mark—the same three vectors in chronological order—is
accepted. The quantitative material lemmas discharge none of these
pointwise coordinates, and this module makes no existence claim for a new Book. -/
namespace ColdStartV13.V0808GainGridBookMarkContract
open MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath actualW actualG)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.V0808GainGridPairLog (pairMark)
open ColdStartV13.V0808GainGridCompactMark (rowVec insertPair)
open scoped BigOperators ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B

theorem norm_slot_sum (C : Data d) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB) (a : Y) (p : B→L[ℝ]ℝ) :
    ‖rowVec C r g₁ g₂ θ a p‖^2 =
      ∑ b : Option Bool, ‖pairPaid r (pairMark (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ a p) b‖^2 := by
  let q := pairPaid r (pairMark (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ a p)
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun b _=>(EuclideanSpace.real_norm_sq_eq (q b)).symm)

/-- Isolate exactly the hypothesis of WideMark.at_length. The marked
Book must provide the right-index atomic vector and its literal raw triple
and covector identifications. For an ancestral row the earlier right
index is reached by left routing through subsequent appends. -/
theorem hMk (C : Data d) (w : N C.p h) (g₀ h₀ g₁ g₂ : ℝ) (θ : X→B≃ᵐB)
    (f : State d (M C.p h)→ℝ) (E : State d (M C.p h)≃State d (M C.p h))
    (bookRow : State d (M C.p h)→Option Bool→X)
    (rawTriple : State d (M C.p h)→Y) (rawTail : State d (M C.p h)→B→L[ℝ]ℝ) :
    let r := radius C.q w.val.2.1 (rayPath w.val)
    let Z := fun y => ENNReal.ofReal (∑ b : Option Bool,‖bookRow y b‖^2)
    (∀ raw,bookRow (E raw) =
      pairPaid r (pairMark (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ (rawTriple raw) (rawTail raw))) →
    (∀ raw,
      let t := draw g₀ h₀ (pack C.p h d raw)
      rawTriple raw=(centerRay C.frame g₀ h₀ w.val t,actualW w.val t,actualG g₀ h₀ w.val t)) →
    (∀ raw,rawTail raw =
      ((fderiv ℝ f raw).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))).comp (insertPair w)) →
    ∀ raw,Z (E raw)=
      ENNReal.ofReal (‖V0808GainGridWideMark.mark C w g₀ h₀ g₁ g₂ θ f raw‖^2) := by
  intro r Z hAtom hRead hTail raw
  let t := draw g₀ h₀ (pack C.p h d raw)
  let a := (centerRay C.frame g₀ h₀ w.val t,actualW w.val t,actualG g₀ h₀ w.val t)
  let p := ((fderiv ℝ f raw).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))).comp (insertPair w)
  change ENNReal.ofReal (∑ b : Option Bool,‖bookRow (E raw) b‖^2)=
      ENNReal.ofReal (‖rowVec C r g₁ g₂ θ a p‖^2)
  rw [hAtom raw,hRead raw,hTail raw]
  exact congrArg ENNReal.ofReal (norm_slot_sum C r g₁ g₂ θ a p).symm

end
end ColdStartV13.V0808GainGridBookMarkContract
