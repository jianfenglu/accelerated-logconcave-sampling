import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806RawTraceRealization
import ColdStartV13.V0808GainPhysicalSlots
import ColdStartV13.VisitStackAuxiliaryFullChronology
import ColdStartV13.VisitStackFullSourceLaw

/-! Literal chart uniqueness, independent of the Hilbert score, any
thermal coefficient, and all priced Book constructors. Both charts
have the same full chronological raw/observed row equations. -/
namespace ColdStartV13.V0808GainStockChartIdentity
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitGrid
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.ClockScheduledHstarPrice (Data)
noncomputable section
variable {d h m n p : ℕ}
local notation "X" => Space d

theorem slots (i : Clock p) (hi : i∈rootIndices p)
    (l : List (Clock p)) (hl : l.length≤h) :
    V0808GainPhysicalSlots.fullSlots i hi l hl =
      VisitStackAuxiliaryFullChronology.fullSlots i hi l hl := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hl' : l.length<h := Nat.lt_of_succ_le hl
    let w := V0808GainPhysicalSlots.atNode i hi l hl'
    let W := slot (some (.inl w))
    let A := slot (some (.inr w))
    change Slots.next (V0808GainPhysicalSlots.fullSlots i hi l hl'.le) W A =
      Slots.next (VisitStackAuxiliaryFullChronology.fullSlots i hi l hl'.le) W A
    exact congrArg (fun s=>Slots.next s W A) (ih hl'.le)

private theorem fitted_eq {r r' : Slots m n} (hr : r.rows.Nodup) (hr' : r'.rows.Nodup)
    (hs : r=r') (e : Tape X n≃Tape X n) : chart r hr e=fitted r' hr' e := by
  cases hs
  rfl

def Read (C : Data d) (i : Clock C.p) (l : List (Clock C.p))
    (hl : l.length+1≤h) (u : UBox) (e : Tape X (l.length+1)≃Tape X (l.length+1)) : Prop :=
  ∀ a b (z : Input C.p (h+1) d),
    let w := rayAt i l (Nat.le_of_succ_le hl)
    e (rawTrace a b i z l,actualW w z,actualG a b w z)=
      (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w u z)

theorem chart_eq (C : Data d) (i j : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length+1≤h) (u : UBox)
    (e e' : Tape X (l.length+1)≃Tape X (l.length+1))
    (he : Read C i l hl u e) (hRead : Read C i l hl u e') :
    chart (V0808GainPhysicalSlots.fullSlots i hi (j::l) hl)
      (V0808GainPhysicalSlots.rows_nodup i hi (j::l) hl) e =
      fitted (VisitStackAuxiliaryFullChronology.fullSlots i hi (j::l) hl)
        (VisitStackAuxiliaryFullChronology.rows_nodup i hi (j::l) hl) e' := by
  have ht : e=e' := V0806RawTraceRealization.unique_chart i j hi l hl 0 0 _ e e' (he 0 0) (hRead 0 0)
  subst e'
  exact fitted_eq _ _ (slots i hi (j::l) hl) e

#assert_standard_axioms ColdStartV13.V0808GainStockChartIdentity.slots
#assert_standard_axioms ColdStartV13.V0808GainStockChartIdentity.chart_eq
end
end ColdStartV13.V0808GainStockChartIdentity
