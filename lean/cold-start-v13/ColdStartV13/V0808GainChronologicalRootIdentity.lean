import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalRootMark
import ColdStartV13.V0808GainRayRowBookWitness
import ColdStartV13.V0806BookPhysicalRead

/-! Identify the real root of the selected local chronological tape from
its literal trace, not from its affine centre or its final assigned radius.
The time is the actual root node time, not the time of the terminal pair. -/
namespace ColdStartV13.V0808GainChronologicalRootIdentity
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitAncestralStack (rawTrace obsTrace)
open ColdStartV13.ComparisonTableTree (Frame rootRadius)
open ColdStartV13.ComparisonPhysicalDraws (Input comparisonZ)
open ColdStartV13.VisitGrid (Clock)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.Quadrature (node)
open ColdStartV13.VisitLocalReadoutGrowth (UBox)
open ColdStartV13.VisitStackScaledPath (Program chart)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
open ColdStartV13.VisitRootMomentumInverse (primitiveWeight)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryFullLabels (slot)
open ColdStartV13.V0808GainChronologicalRootMark (rootProgram rootPoint rootTag)
open ColdStartV13.V0808GainRayRowBookWitness (LocalTape)
open scoped BigOperators
noncomputable section
variable {d h p n : ℕ} {q L : ℝ}
local notation "X" => Space d

def fibre (F : Frame p q L X) (hp : 1≤p) (i : Clock p) (z : X×X) : X :=
  z.2-∑ j,primitiveWeight p hp (node ((2^p)^2) i) j •
    F.force (rootRadius p j) (F.rootSolve z.1 z.2 j)

theorem root_tag (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h) :
    rootTag (V0808GainPhysicalSlots.fullSlots i hi l hl)=slot (p:=p) (h:=h) none := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    change rootTag (V0808GainPhysicalSlots.fullSlots i hi l (by simp only [List.length_cons] at hl; omega))=_
    exact ih _

theorem root_chart (P : Program X n) (y : Tape X n) :
    rootPoint (chart P y)=chart (rootProgram P) (rootPoint y) := by
  induction P with
  | root t f => rfl
  | block P a b f ih => exact ih y.1

theorem root_raw (i : Clock p) (l : List (Clock p)) (z : Input p (h+1) d)
    (g₁ g₂ : ℝ) :
    rootPoint (rawTrace g₁ g₂ i z l)=(z.1.1,comparisonZ g₁ g₂ z) := by
  induction l with
  | nil => rfl
  | cons k l ih => exact ih

theorem root_obs (F : Frame p q L X) (hp : 1≤p) (i : Clock p)
    (l : List (Clock p)) (hl : l.length≤h) (z : Input p (h+1) d) (g₁ g₂ : ℝ) :
    rootPoint (obsTrace F hp g₁ g₂ i z l hl)=
      (z.1.1,fibre F hp i (z.1.1,comparisonZ g₁ g₂ z)) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    change rootPoint (obsTrace F hp g₁ g₂ i z l (by simp only [List.length_cons] at hl; omega))=_
    exact ih _

private theorem clock {F : Frame p q L X} {i : Clock p} {l : List (Clock p)}
    {R : Radii l.length} {P : Program X l.length}
    (T : LiteralChronology (depth:=h) F i l R P) :
    ∃ f : X×X→X,rootProgram P=.root (node ((2^p)^2) i/2) f := by
  induction T with
  | nil f => exact ⟨f,rfl⟩
  | append => assumption

theorem actual (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (u : UBox) (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (T : LocalTape (h:=h) C i l u e)
    {R : Radii (l.length+1)} {P : Program X (l.length+1)}
    (hTag : TaggedEndpoint (depth:=h) C.frame i l R P) (he : ∀ y,e y=chart P y) :
    rootProgram P=.root (node ((2^C.p)^2) i/2) (fibre C.frame C.p1 i) := by
  obtain ⟨hl,hTrace⟩ := T.1
  have hP : ∃ f : X×X→X,rootProgram P=.root (node ((2^C.p)^2) i/2) f := by
    cases hTag with
    | append hP _ _ _ _ _ _ _ => exact clock hP
  obtain ⟨f,hf⟩ := hP
  rw [hf]
  congr 1
  funext y
  obtain ⟨z,hz⟩ :=
    V0806BookPhysicalRead.trace_surj (d:=d) (h:=h) i hi ([] : List (Clock C.p)) (by simp) 0 0 y
  have hy : (z.1.1,comparisonZ 0 0 z)=y := hz
  let w := VisitAncestralStack.rayAt i l hl.le
  let raw : Tape X (l.length+1) :=
    (rawTrace 0 0 i z l, VisitLocalActualRayEnvelope.actualW w z,
      VisitLocalActualRayEnvelope.actualG 0 0 w z)
  let obs : Tape X (l.length+1) :=
    (obsTrace C.frame C.p1 0 0 i z l hl.le,
      VisitLocalActualRayEnvelope.actualLocalReadout C.frame 0 0 w u z)
  have hTrace' : e raw=obs := hTrace 0 0 z
  have hChart : chart P raw=obs := (he raw).symm.trans hTrace'
  have hRoot : chart (rootProgram P) (rootPoint raw)=rootPoint obs :=
    (root_chart P raw).symm.trans (congrArg (rootPoint (n:=l.length+1)) hChart)
  rw [hf] at hRoot
  change ((rootPoint raw).1,f (rootPoint raw))=rootPoint obs at hRoot
  have hRaw : rootPoint raw=(z.1.1,comparisonZ 0 0 z) := root_raw i l z 0 0
  have hObs : rootPoint obs=(z.1.1,fibre C.frame C.p1 i (z.1.1,comparisonZ 0 0 z)) :=
    root_obs C.frame C.p1 i l hl.le z 0 0
  exact (congrArg f (hRaw.trans hy)).symm.trans
    ((congrArg Prod.snd hRoot).trans
      ((congrArg Prod.snd hObs).trans (congrArg (fibre C.frame C.p1 i) hy)))

end
end ColdStartV13.V0808GainChronologicalRootIdentity
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRootIdentity.actual
#print axioms ColdStartV13.V0808GainChronologicalRootIdentity.actual
