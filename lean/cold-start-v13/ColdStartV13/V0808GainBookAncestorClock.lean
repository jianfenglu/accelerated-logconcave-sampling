import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitCoefficientLocalPiolaChart
import ColdStartV13.VisitLocalActualRayEnvelope

/-! The true predecessor output clocks in a single original Book.
The list stores the newest ancestor first; the stage's depth equals
the length of its earlier tail. No clock is set to zero on a visited
predecessor unless this is the value of its original grid node. -/
namespace ColdStartV13.V0808GainBookAncestorClock
open Set
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitGrid (Clock outIndex last_node mid_node)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.VisitCoefficientLocalPiolaChart (times u01)
noncomputable section
variable {d p : ℕ}

/-- Search by chronological depth, counting from the original root.
A newly appended original predecessor is selected only at the next
depth and does not change any earlier physical choice. -/
def clockAt : List (Clock p)→ℕ→Option (Clock p)
  | [],_ => none
  | k::l,n => if n=l.length then some k else clockAt l n

def choice (C : Data d) (l : List (Clock C.p)) : C.ClockChoice :=
  fun _ a=>(clockAt l a.1.val).elim ⟨0,by constructor <;> norm_num⟩
    (fun k=>(boxNode (outIndex k)).1)

theorem old (C : Data d) (i : Root C.p) (a : Prefix C.p C.H)
    (l : List (Clock C.p)) (k : Clock C.p) (ha : a.1.val<l.length) :
    choice C (k::l) i a=choice C l i a := by
  unfold choice
  rw [clockAt,ite_eq_right (ne_of_lt ha)]

/-- If the selected current block is itself a physical clock
output, keep its actual current clock while preserving every
earlier Book clock. Other unvisited rows only enlarge the bound. -/
def withCurrent (C : Data d) (l : List (Clock C.p)) (u : C.ClockChoice) : C.ClockChoice :=
  fun i a=>if a.1.val<l.length then choice C l i a else u i a

theorem withCurrent_before (C : Data d) (l : List (Clock C.p)) (u : C.ClockChoice)
    (i : Root C.p) (a : Prefix C.p C.H) (ha : a.1.val<l.length) :
    withCurrent C l u i a=choice C l i a := ite_eq_left ha

theorem withCurrent_current (C : Data d) (l : List (Clock C.p)) (u : C.ClockChoice)
    (i : Root C.p) (a : Prefix C.p C.H) (ha : a.1.val=l.length) :
    withCurrent C l u i a=u i a := ite_eq_right (by rw [ha]; exact Nat.lt_irrefl _)

/-- Exact clock, last-node displacement time, and mid-node angle
of the original chronological output stage. -/
theorem output (C : Data d) (i : Root C.p) (a : Prefix C.p C.H)
    (l : List (Clock C.p)) (k : Clock C.p) (ha : a.1.val=l.length) :
    times true (choice C (k::l) i a)=boxNode (outIndex k) := by
  have hc : choice C (k::l) i a=(boxNode (outIndex k)).1 := by
    unfold choice
    rw [clockAt,ite_eq_left ha]
    rfl
  rw [hc]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Subtype.ext
      change (1:ℝ)=ColdStartV13.Quadrature.node (2^C.p) (2^C.p)
      exact (last_node C.p).symm
    · apply Subtype.ext
      change (1/2:ℝ)=ColdStartV13.Quadrature.node (2^C.p) (2^C.p/2)
      exact (mid_node C.p1).symm

#assert_standard_axioms ColdStartV13.V0808GainBookAncestorClock.old
#assert_standard_axioms ColdStartV13.V0808GainBookAncestorClock.output
#assert_standard_axioms ColdStartV13.V0808GainBookAncestorClock.withCurrent_before
#assert_standard_axioms ColdStartV13.V0808GainBookAncestorClock.withCurrent_current
end
end ColdStartV13.V0808GainBookAncestorClock
