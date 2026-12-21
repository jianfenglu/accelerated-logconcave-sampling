import ColdStartV13.VisitStackAuxiliaryFullChronology
import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitMeanForceAncestralLiteralChronology

namespace ColdStartV13.VisitStackWholeTreePhysicalRadius
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots atNode)
open ColdStartV13.VisitNativeChronologicalBridge (relativeRadius label)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
noncomputable section
variable {d p h : ℕ} {q L : ℝ}

def rowRadius (q : ℝ) : Ix p h→ℝ
  | none => 1
  | some (.inl w) => radius q w.val.2.1 (rayPath w.val)
  | some (.inr w) => radius q w.val.2.1 (rayPath w.val)

/-- Every complete-tree W/G tag receives its native radius; the
initial root, unused input directions and spare keep scale one. -/
def physicalRadius (q : ℝ) (k : Fin (M p h)) : ℝ :=
  if hk : ∃j : Ix p h,slot j=k then rowRadius q hk.choose else 1

theorem at_slot (q : ℝ) (j : Ix p h) : physicalRadius q (slot j)=rowRadius q j := by
  have hTag : ∃k : Ix p h,slot k=slot j := ⟨j,rfl⟩
  unfold physicalRadius
  rw [dite_eq_left hTag]
  have hPick : slot hTag.choose=slot j := hTag.choose_spec
  exact congrArg (rowRadius q) (slot_inj hPick)

theorem bounds (F : Frame p q L (V (Fin d))) (k : Fin (M p h)) :
    0<physicalRadius q k ∧ physicalRadius q k≤1 := by
  unfold physicalRadius
  split_ifs with hk
  · cases hk.choose with
    | none => exact ⟨zero_lt_one,le_rfl⟩
    | some b =>
      cases b with
      | inl w => exact radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
      | inr w => exact radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
  · exact ⟨zero_lt_one,le_rfl⟩

/-- On every original physical path the global diagonal agrees
exactly with the chronological recursive scale, on both W/G tags. -/
theorem on_path {F : Frame p q L (V (Fin d))} {i : Clock p}
    (hi : i∈rootIndices p) {l : List (Clock p)} {R : Radii l.length}
    {P : Program (V (Fin d)) l.length}
    (hTag : LiteralChronology (depth:=h) F i l R P) (hl : l.length≤h) (j : Idx l.length) :
    physicalRadius q (label (fullSlots i hi l hl) j)=relativeRadius R j := by
  induction hTag with
  | nil f => exact at_slot q (none : Ix p h)
  | @append l R P v hTag r hr a b f hr₀ ha hb hParent ih =>
    let hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    cases j with
    | inl j => exact ih hl'.le j
    | inr j =>
      cases j
      · change physicalRadius q (slot (some (.inl (atNode i hi l hl'))))=r
        rw [at_slot,hr₀]
        change radius q i (rayPath (rayAt i l hl'.le))=radius q i l
        rw [rayPath_rayAt]
      · change physicalRadius q (slot (some (.inr (atNode i hi l hl'))))=r
        rw [at_slot,hr₀]
        change radius q i (rayPath (rayAt i l hl'.le))=radius q i l
        rw [rayPath_rayAt]

/-- The endpoint and its two actual signed gains can vary: its scale
depends only on the same original ancestry address. -/
theorem on_append {F : Frame p q L (V (Fin d))} {i k : Clock p} (hi : i∈rootIndices p)
    {l : List (Clock p)} {R : Radii l.length} {P : Program (V (Fin d)) l.length}
    (hTag : LiteralChronology (depth:=h) F i l R P) (hl : l.length+1≤h)
    (r : ℝ) (hr : 0<r) (hRad : r=radius q i l)
    (j : Idx (l.length+1)) :
    physicalRadius q (label (fullSlots i hi (k::l) hl) j)=relativeRadius (.append R r hr) j := by
  let hl' : l.length<h := by omega
  cases j with
  | inl j => exact on_path hi hTag hl'.le j
  | inr j =>
    cases j
    · change physicalRadius q (slot (some (.inl (atNode i hi l hl'))))=r
      rw [at_slot,hRad]
      change radius q i (rayPath (rayAt i l hl'.le))=radius q i l
      rw [rayPath_rayAt]
    · change physicalRadius q (slot (some (.inr (atNode i hi l hl'))))=r
      rw [at_slot,hRad]
      change radius q i (rayPath (rayAt i l hl'.le))=radius q i l
      rw [rayPath_rayAt]

end
end ColdStartV13.VisitStackWholeTreePhysicalRadius
#print axioms ColdStartV13.VisitStackWholeTreePhysicalRadius.at_slot
#print axioms ColdStartV13.VisitStackWholeTreePhysicalRadius.bounds
#print axioms ColdStartV13.VisitStackWholeTreePhysicalRadius.on_path
#print axioms ColdStartV13.VisitStackWholeTreePhysicalRadius.on_append
