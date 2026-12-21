import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectFourthWidth
import ColdStartV13.VisitTerminalAllLabels

/-! Instantiate the verified padded-width price on the original complete
canonical physical roster, with no cardinality, witness or law premise. -/
namespace ColdStartV13.V0808DirectFourthCanonicalRoster
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitProjectionWeights (physicalWeights)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitTerminalAllLabels (size paths ord key present paths_inj)
noncomputable section
variable {d : ℕ}

theorem height (C : Data d) : C.H-1+1=C.H := by
  have hk := C.k16
  unfold Data.H
  omega

theorem membership (C : Data d) :
    ∀ i : Fin (size C.p (C.H-1)), ∃ w,
      (paths C.p (C.H-1) i,w)∈physicalWeights C.p C.H := by
  intro i
  let z := (ord (p:=C.p) (h:=C.H-1)).symm i
  obtain ⟨w,hw⟩ := present z
  refine ⟨w,?_⟩
  change (key z,w)∈physicalWeights C.p C.H
  simpa only [height C] using hw

theorem width (C : Data d) (g₁ g₂ : ℝ) :
    (((paddedRows C.p (C.H-1+1) (size C.p (C.H-1)) g₁ g₂).length+1 : ℕ) : ℝ)
      ≤ (2:ℝ)^C.L := by
  have h := V0808DirectFourthWidth.scheduled_width C (size C.p (C.H-1)) g₁ g₂
    (paths C.p (C.H-1)) (paths_inj C.p (C.H-1)) (membership C)
  rw [height C]
  exact h

end
end ColdStartV13.V0808DirectFourthCanonicalRoster
#assert_standard_axioms ColdStartV13.V0808DirectFourthCanonicalRoster.height
#assert_standard_axioms ColdStartV13.V0808DirectFourthCanonicalRoster.membership
#assert_standard_axioms ColdStartV13.V0808DirectFourthCanonicalRoster.width
#print axioms ColdStartV13.V0808DirectFourthCanonicalRoster.width
