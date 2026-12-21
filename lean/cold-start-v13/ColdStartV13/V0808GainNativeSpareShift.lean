import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitNativeTraceReinsertion
import ColdStartV13.VisitStackAuxiliaryFullLabels
import ColdStartV13.VisitNativeAncestralDensity

/-! The spare is untouched by the very same native fitted chart used for
the center and W; no reselection of an equivalent chart is involved. -/
namespace ColdStartV13.V0808GainNativeSpareShift
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot not_spare)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
noncomputable section
variable {d m n p h : ℕ}
local notation "X" => Space d

/-- Applies directly to `VisitStackFullSourceLaw.fitted` by definitional
equality: both are the same parallelChart, with identical pack and fill. -/
theorem chart_spare (r : Slots m n) (hr : r.rows.Nodup)
    (e : Tape X n≃Tape X n) (sp : Fin m) (hOff : sp∉r.rows) :
    let E := chart r hr e
    (∀ y,peek sp (E y)=peek sp y) ∧
    ∀ (y : State d m) (z : X), E (y+atom sp z)=E y+atom sp z := by
  intro E
  refine ⟨fun y=>(chart_off r hr e sp hOff y).1,?_⟩
  intro y z
  change write r (y+atom sp z) (e (r.pack (y+atom sp z)))=
    write r y (e (r.pack y))+atom sp z
  have hRead : r.pack (y+atom sp z)=r.pack y := by
    rw [map_add,pack_atom_zero r sp hOff,add_zero]
  simp only [write,hRead]
  abel

/-- The exact root-only ray constructs this singleton pack of the original
comparison momentum label. The true last coordinate remains untested. -/
theorem root (e : Tape X 0≃Tape X 0) :
    let r : Slots (M p h) 0 := .root (slot (p:=p) (h:=h) none)
    let hr : r.rows.Nodup := List.nodup_singleton _
    let E := chart r hr e
    let sp := Fin.last (physicalCount p h+size p h)
    (∀ y,peek sp (E y)=peek sp y) ∧
    ∀ (y : State d (M p h)) (z : X), E (y+atom sp z)=E y+atom sp z := by
  intro r hr E sp
  have hOff : sp∉r.rows := by
    change sp∉[slot (p:=p) (h:=h) none]
    intro hsp
    exact not_spare none (List.mem_singleton.mp hsp).symm
  exact chart_spare r hr e sp hOff

#print axioms chart_spare
#assert_standard_axioms ColdStartV13.V0808GainNativeSpareShift.chart_spare
#print axioms root
#assert_standard_axioms ColdStartV13.V0808GainNativeSpareShift.root
end
end ColdStartV13.V0808GainNativeSpareShift
