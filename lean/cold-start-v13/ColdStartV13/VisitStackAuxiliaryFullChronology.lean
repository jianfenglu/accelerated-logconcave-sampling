import ColdStartV13.VisitStackAuxiliaryFullLabels
import ColdStartV13.VisitStackAuxiliaryRawTailRouting
import ColdStartV13.VisitStackMarkArrayOnly
import ColdStartV13.VisitAncestralStack

namespace ColdStartV13.VisitStackAuxiliaryFullChronology
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitStackAuxiliaryFullLabels ColdStartV13.VisitStackAuxiliaryRawTailRouting
open ColdStartV13.VisitStackBookLagStep ColdStartV13.VisitStackMarkArrayOnly
open scoped RealInnerProductSpace
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d

def atNode (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length<h) : N p h :=
  ⟨rayAt i l hl.le,hl,hi⟩

/-- A chronological word embedded in the actual complete compact tag
enumeration. The W label is `ord` of the physical prefix, not its
position in this one word. -/
def fullSlots (i : Clock p) (hi : i∈rootIndices p) :
    (l : List (Clock p))→l.length≤h→Slots (M p h) l.length
  | [],_ => .root (slot none)
  | _::l,hl =>
    let hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let w := atNode i hi l hl'
    .next (fullSlots i hi l hl'.le) (slot (some (.inl w))) (slot (some (.inr w)))

def labels (i : Clock p) (hi : i∈rootIndices p) :
    (l : List (Clock p))→l.length≤h→List (Ix p h)
  | [],_ => [none]
  | _::l,hl =>
    let hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let w := atNode i hi l hl'
    some (.inl w)::some (.inr w)::labels i hi l hl'.le

def labelLevel : Ix p h→ℕ
  | none => 0
  | some (.inl w) => w.val.1.val+1
  | some (.inr w) => w.val.1.val+1

theorem label_le (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h)
    (j : Ix p h) (hj : j∈labels i hi l hl) : labelLevel j≤l.length := by
  induction l with
  | nil =>
    have he : j=none := List.mem_singleton.mp hj
    subst j
    exact le_rfl
  | cons k l ih =>
    let hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let w := atNode i hi l hl'
    change j∈some (.inl w)::some (.inr w)::labels i hi l hl'.le at hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact le_rfl
    rcases List.mem_cons.mp hj with rfl|hj
    · exact le_rfl
    exact (ih hl'.le hj).trans (Nat.le_succ _)

theorem labels_nodup (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h) :
    (labels i hi l hl).Nodup := by
  induction l with
  | nil => exact List.nodup_singleton _
  | cons k l ih =>
    let hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let w := atNode i hi l hl'
    change (some (.inl w)::some (.inr w)::labels i hi l hl'.le).Nodup
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,ih hl'.le⟩⟩
    · intro hj
      rcases List.mem_cons.mp hj with hj|hj
      · cases hj
      · have hh := label_le i hi l hl'.le _ hj
        change l.length+1≤l.length at hh
        omega
    · intro hj
      have hh := label_le i hi l hl'.le _ hj
      change l.length+1≤l.length at hh
      omega

theorem rows_eq (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h) :
    (fullSlots i hi l hl).rows=(labels i hi l hl).map slot := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    let hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let w := atNode i hi l hl'
    change slot (some (.inl w))::slot (some (.inr w))::(fullSlots i hi l hl'.le).rows=
      slot (some (.inl w))::slot (some (.inr w))::(labels i hi l hl'.le).map slot
    rw [ih hl'.le]

theorem rows_nodup (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h) :
    (fullSlots i hi l hl).rows.Nodup := by
  rw [rows_eq]
  exact (labels_nodup i hi l hl).map slot_inj

/-- The momentum restriction in the actual full-tree Book uses the
literal compact W/G tags of the last prefix. -/
theorem tail (i k : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length+1≤h)
    (Z : ArraySpace (M p h) d) :
    let w := atNode i hi l (by omega)
    rawTail ((arrayCovector Z).comp (fullSlots i hi (k::l) hl).fill)=
      (innerSL ℝ Z).comp (pairPort (slot (some (.inl w))) (slot (some (.inr w)))) := by
  intro w
  have hp (v : ArraySpace (M p h) d) : arrayCovector Z (0,v)=inner ℝ Z v := by
    change ((toDual ℝ (ArraySpace (M p h) d)) Z) v=inner ℝ Z v
    simp only [toDual_apply_apply]
  exact raw_tail (fullSlots i hi l (by omega)) _ _ (arrayCovector Z) Z hp
end
end ColdStartV13.VisitStackAuxiliaryFullChronology
#print axioms ColdStartV13.VisitStackAuxiliaryFullChronology.rows_nodup
#print axioms ColdStartV13.VisitStackAuxiliaryFullChronology.tail
