import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainLiteralLocalK
import ColdStartV13.V0808GainGridBookPrefix

/-! The literal Book centre and the affine parameter in the actual
gain density are the same at every full observed tape, not only on the
sampled support. This uses the exact ordered prefix weights before
the current two signed chamber weights are appended. -/
namespace ColdStartV13.V0808GainBookCenter
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeChronologicalBridge (packs_position)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackActualReferenceProduct (origin)
open ColdStartV13.VisitStackProgramRoutes (pack unpack)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitTriangularTrace (Tape nextCenter)
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitGrid (Clock)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.VisitShift (endpoint)
open ColdStartV13.Quadrature (node)
open ColdStartV13.V0808GainLiteralLocalK (prefixCoeff addPair observed append_observed exact_padded)
noncomputable section
variable {d m h : ℕ}
local notation "X" => Space d

private theorem origin_pack {n : ℕ} (x : X) (v : ColdStartV13.VisitStackProgramRoutes.Array X n) :
    origin (pack x v)=x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih v.1

theorem «prefix» (C : Data d) (i : Clock C.p) {l : List (Clock C.p)}
    {R : Radii l.length} {P : Program X l.length}
    (B : LiteralChronology (depth:=h) C.frame i l R P) (y : Tape X l.length) :
    center P y=origin y+observed (prefixCoeff C.q i l) y := by
  induction B with
  | nil f =>
    change y.1+(node ((2^C.p)^2) i/2) • y.2=
      y.1+∑ _ : Unit,(node ((2^C.p)^2) i/2) • y.2
    simp
  | @append l R P j _ r hr a b f hrs ha hb _ ih =>
    subst r
    subst a
    subst b
    change center P y.1+(radius C.q i l*endpoint (C.q^2)) • y.2.1+(0:ℝ) • y.2.2=
      origin y.1+observed (addPair (prefixCoeff C.q i l) (radius C.q i l*endpoint (C.q^2)) 0)
        (y.1,y.2)
    rw [append_observed,ih]
    abel

/-- Same coefficient of the final pair, on the same already fixed
prefix. The result is global because chronological slots are affine
reads, not a fitted law selected a second time. -/
theorem append (C : Data d) (i : Clock C.p) {l : List (Clock C.p)}
    {R : Radii l.length} {P : Program X l.length}
    (B : LiteralChronology (depth:=h) C.frame i l R P)
    (a b : ℝ) (f : X×(X×X)→X×X)
    (r : Slots m (l.length+1)) (hr : r.rows.Nodup)
    (sp : Fin m) (hsp : sp∉r.rows) :
    let w := addPair (prefixCoeff C.q i l) a b
    ∃ c : Fin m→ℝ,c sp=0 ∧ (∑ j,(c j)^2)=∑ j,(w j)^2 ∧
      ∀ y : State d m,center (.block P a b f) (r.pack y)=y.1+(lift (d:=d) c).adjoint y.2 := by
  intro w
  obtain ⟨c,hoff,hm,hD⟩ := exact_padded (d:=d) r hr sp hsp w
  refine ⟨c,hoff,hm,fun y=>?_⟩
  have hOrigin : origin (r.pack y)=y.1 :=
    (congrArg origin (packs_position r y)).trans (origin_pack _ _)
  let t := r.pack y
  have hf : center (.block P a b f) t=origin t+observed w t := by
    change center P t.1+a • t.2.1+b • t.2.2=origin t.1+
      observed (addPair (prefixCoeff C.q i l) a b) (t.1,t.2)
    rw [append_observed,«prefix» C i B]
    abel
  exact hf.trans (congrArg₂ (·+·) hOrigin (hD y).symm)

/-- Use the coefficient vector already retained by LocalMaterial
or EnteringMaterial. No fresh vector is selected by this receiver. -/
theorem exact (C : Data d) (i : Clock C.p) {l : List (Clock C.p)}
    {R : Radii l.length} {P : Program X l.length}
    (B : LiteralChronology (depth:=h) C.frame i l R P)
    (a b : ℝ) (f : X×(X×X)→X×X) (r : Slots m (l.length+1))
    (D : ArraySpace m d→L[ℝ]X)
    (hD : ∀ y : State d m,D y.2=observed (addPair (prefixCoeff C.q i l) a b) (r.pack y)) :
    ∀ y : State d m,center (.block P a b f) (r.pack y)=y.1+D y.2 := by
  intro y
  have hOrigin : origin (r.pack y)=y.1 :=
    (congrArg origin (packs_position r y)).trans (origin_pack _ _)
  let t := r.pack y
  have hf : center (.block P a b f) t=origin t+observed (addPair (prefixCoeff C.q i l) a b) t := by
    change center P t.1+a • t.2.1+b • t.2.2=origin t.1+
      observed (addPair (prefixCoeff C.q i l) a b) (t.1,t.2)
    rw [append_observed,«prefix» C i B]
    abel
  exact hf.trans (congrArg₂ (·+·) hOrigin (hD y).symm)

#assert_standard_axioms ColdStartV13.V0808GainBookCenter.prefix
#assert_standard_axioms ColdStartV13.V0808GainBookCenter.append
#assert_standard_axioms ColdStartV13.V0808GainBookCenter.exact
end
end ColdStartV13.V0808GainBookCenter
