import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackAuxiliaryFullLabels
import ColdStartV13.VisitAncestralStack
import ColdStartV13.VisitNativeChronologicalBridge

/-! Literal compact address chronology only, without the separate lag Book. -/
namespace ColdStartV13.V0808GainPhysicalSlots
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitStackAuxiliaryFullLabels

open scoped RealInnerProductSpace
noncomputable section
variable {p h : ℕ}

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

end
end ColdStartV13.V0808GainPhysicalSlots
#print axioms ColdStartV13.V0808GainPhysicalSlots.rows_eq
#assert_standard_axioms ColdStartV13.V0808GainPhysicalSlots.rows_eq
#print axioms ColdStartV13.V0808GainPhysicalSlots.rows_nodup
#assert_standard_axioms ColdStartV13.V0808GainPhysicalSlots.rows_nodup
