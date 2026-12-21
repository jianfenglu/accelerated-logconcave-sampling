import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainBookRootCoordinate
import ColdStartV13.VisitStackAuxiliaryBPActualRootOriginalBundle

/-! The root of an arbitrary original chronological Book, returned
as the same root mark on the full native chart observation. The
root-only reinserted E₀ is used just to obtain its tape coordinates,
not as the observed law. -/
namespace ColdStartV13.V0808GainBookRootSlot
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitNativeTraceRead (Slots pack_fill)
open ColdStartV13.VisitTraceExtension (read_replace)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTriangularTrace (Tape extend)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackBookSourceSmooth (rootLog)
open ColdStartV13.VisitStackLocalLagLift (mark)
open ColdStartV13.VisitStackPaidRiesz (rootPaid)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open scoped BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The actual root tape consumes the correct restricted raw
covector and then returns to the enclosing full observed law. -/
theorem actual (C : Data d) (t : ℝ) (f : X×X→X) (θ : X→X≃ᵐX)
    (j : Fin (0+1)→Tape X 0→ℝ)
    (F : State d (M C.p h)→ℝ) (z : State d (M C.p h))
    (E : State d (M C.p h)≃State d (M C.p h)) :
    let μ := gibbs (scaledPotential C.U C.a)
    let s : Slots (M C.p h) 0 := .root (slot none)
    let e := extend (Equiv.refl X) id (fun x=>(θ x).toEquiv)
    let E₀ := chart s (by exact List.nodup_singleton _) e
    let y := s.pack (E₀ z)
    let q := (fderiv ℝ F z).comp s.fill
    ∀ K : Bool→X, Marked μ .root (.root t f) e j y q K →
    (∑ k : Bool,‖K k‖^2)=
      ‖VisitStackAuxiliaryBPActualRootView.rootView C t E θ F
        (ColdStartV13.VisitTerminalActualUpperLaw.pack (E z))‖^2 := by
  intro μ s e E₀ y q K hK
  let k := slot (p:=C.p) (h:=h) none
  have hs : s.rows.Nodup := by change [k].Nodup; simp
  have hY : y=e (s.pack z) :=
    read_replace s.pack s.fill (pack_fill s hs) e z
  have hChart : VisitStackLocalLagLift.chart (fun x=>(θ x).toEquiv)=e := by
    apply Equiv.ext
    intro v
    rfl
  have hInv : (VisitStackLocalLagLift.chart (fun x=>(θ x).toEquiv)).symm y=
      (z.1,readBlock k z.2) := by
    rw [hChart,hY]
    change e.symm (e (z.1,readBlock k z.2))=(z.1,readBlock k z.2)
    exact e.symm_apply_apply _
  let Q := ((fderiv ℝ F z).comp
    (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))).comp (port k)
  have hP : q.comp (ContinuousLinearMap.inr ℝ X X)=Q := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hM (b : Bool) : K b=
      rootPaid (mark (fun x=>(θ x).toEquiv) (rootLog μ t θ)
        (z.1,readBlock k z.2) Q) b := by
    rw [V0808GainBookRootCoordinate.marked_root μ hK t f θ rfl rfl b,hInv,hP]
  simp_rw [hM]
  rw [VisitStackAuxiliaryBPActualRootView.at_chart]
  exact V0808GainBookRootCoordinate.root C t θ (z.1,readBlock k z.2) Q

#assert_standard_axioms ColdStartV13.V0808GainBookRootSlot.actual
end
end ColdStartV13.V0808GainBookRootSlot
