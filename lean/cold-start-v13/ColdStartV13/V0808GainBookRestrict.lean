import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainGridBookAnyRight

/-! One left move inside the original marked Book. The smaller
chart is only a deterministic way to restrict the *same raw point*
and the *same raw ambient covector*. All later law integrations may
stay on the full observed chart. -/
namespace ColdStartV13.V0808GainBookRestrict
open MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitNativeTraceRead (pack_fill)
open ColdStartV13.VisitTraceExtension (read_replace)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTriangularTrace (Tape extend)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackBookLagStep (rawPrefix)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitGrid (Clock)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup)
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- Lift the stock `marked_left` into the actual full compact
layout. Neither re-sampling nor changing likelihood is allowed:
the raw State and ambient fderiv are unchanged along earlier tags. -/
theorem left (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (v : Clock C.p) (l : List (Clock C.p)) (hl : l.length<h)
    (μ : Measure X) (R : Radii l.length) (P : Program X l.length)
    (c : Tape X l.length≃Tape X l.length)
    (j : Fin (l.length+1)→Tape X l.length→ℝ)
    {r : ℝ} (hr : 0<r) (a b : ℝ) (θ : X→B≃ᵐB) (f : X×B→B)
    (J : Tape X (l.length+1)→ℝ)
    (z : State d (M C.p h)) (Q : State d (M C.p h)→L[ℝ]ℝ) :
    let s := fullSlots i hi (v::l) (Nat.succ_le_of_lt hl)
    let s₀ := fullSlots i hi l hl.le
    let e := extend c (center P) (fun x=>(θ x).toEquiv)
    let E := chart s (rows_nodup i hi (v::l) (Nat.succ_le_of_lt hl)) e
    let E₀ := chart s₀ (rows_nodup i hi l hl.le) c
    let y := s.pack (E z)
    let q := Q.comp s.fill
    let j' := Fin.snoc (fun k (w : Tape X (l.length+1))=>j k w.1) J
    ∀ K : ReadIdx (l.length+1)→X,
      Marked μ (R.append r hr) (Program.block P a b f) e j' y q K →
        Marked μ R P c j (s₀.pack (E₀ z)) (Q.comp s₀.fill) (fun k=>K (Sum.inl k)) := by
  intro s s₀ e E E₀ y q j' K hK
  have hs := rows_nodup i hi (v::l) (Nat.succ_le_of_lt hl)
  have h₀ := rows_nodup i hi l hl.le
  have hFull : s.pack (E z)=e (s.pack z) :=
    read_replace s.pack s.fill (pack_fill s hs) e z
  have hPrefix : s₀.pack (E₀ z)=c (s₀.pack z) :=
    read_replace s₀.pack s₀.fill (pack_fill s₀ h₀) c z
  have hY : y.1=s₀.pack (E₀ z) := by
    change (s.pack (E z)).1=s₀.pack (E₀ z)
    rw [hFull,hPrefix]
    rfl
  have hQ : rawPrefix q=Q.comp s₀.fill :=
    V0808GainGridBookNativeLast.raw_prefix C i hi v l hl Q
  have h := V0808GainGridBookMarkedProjection.marked_left μ hK R P r hr a b c θ f j J
    rfl rfl rfl rfl
  rw [hY,hQ] at h
  exact h

#assert_standard_axioms ColdStartV13.V0808GainBookRestrict.left
end
end ColdStartV13.V0808GainBookRestrict
