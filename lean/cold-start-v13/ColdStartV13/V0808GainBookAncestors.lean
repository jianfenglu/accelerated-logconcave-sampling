import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainPhysicalSlots
import ColdStartV13.V0808GainBookAncestorClock
import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress

/-! Finite injective list of genuine original node addresses of the
Book. The root is not counted as a local node; each next mark group
has exactly one node, at its physical depth. The latest predecessor
is the head because the original chronological word is reversed. -/
namespace ColdStartV13.V0808GainBookAncestors
open ColdStartV13.VisitGrid (Clock outIndex)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientLocalPiolaChart (times)
open ColdStartV13.VisitStackAuxiliaryFullLabels (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.V0808GainPhysicalSlots (atNode)
open scoped BigOperators ENNReal
noncomputable section
variable {d p h : ℕ}

def nodes (i : Clock p) (hi : i∈rootIndices p) :
    (l : List (Clock p))→l.length≤h→List (N p h)
  | [],_ => []
  | _::l,hl =>
    let hl' : l.length<h := by
      simpa only [List.length_cons,Nat.succ_le_iff] using hl
    atNode i hi l hl' :: nodes i hi l hl'.le

theorem depth_lt (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length≤h) (w : N p h) (hw : w∈nodes i hi l hl) :
    w.val.1.val<l.length := by
  induction l with
  | nil => simp [nodes] at hw
  | cons k l ih =>
    let hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    change w∈atNode i hi l hl' :: nodes i hi l hl'.le at hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact Nat.lt_succ_self _
    · exact (ih hl'.le hw).trans (Nat.lt_succ_self _)

theorem nodup (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length≤h) : (nodes i hi l hl).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons k l ih =>
    let hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    change (atNode i hi l hl'::nodes i hi l hl'.le).Nodup
    refine List.nodup_cons.mpr ⟨?_,ih hl'.le⟩
    intro hw
    have hn := depth_lt i hi l hl'.le _ hw
    exact (Nat.lt_irrefl l.length) hn

/-- Passing the RHS to the stock finite original whole bank adds
only nonnegative unvisited terms. No additional path cardinal factor. -/
theorem bank (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length≤h) (f : N p h→ℝ≥0∞) :
    ((nodes i hi l hl).map f).sum≤∑ w,f w := by
  classical
  let L := nodes i hi l hl
  have hL : L.Nodup := nodup i hi l hl
  rw [←List.sum_toFinset f hL]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ L.toFinset) (fun _ _ _=>zero_le)

theorem last_clock (C : Data d) (H : C.H=h+1) (i : Clock C.p)
    (hi : i∈rootIndices C.p) (l : List (Clock C.p)) (k : Clock C.p) (hl : l.length<h) :
    let w := atNode i hi l hl
    let u := V0808GainBookAncestorClock.choice C (k::l)
    times true (u (root C w) (branch C H w))=boxNode (outIndex k) :=
  V0808GainBookAncestorClock.output C _ _ l k rfl

theorem old_clock (C : Data d) (H : C.H=h+1) (i : Clock C.p)
    (hi : i∈rootIndices C.p) (l : List (Clock C.p)) (k : Clock C.p)
    (hl : l.length≤h) (w : N C.p h) (hw : w∈nodes i hi l hl) :
    V0808GainBookAncestorClock.choice C (k::l) (root C w) (branch C H w)=
    V0808GainBookAncestorClock.choice C l (root C w) (branch C H w) :=
  V0808GainBookAncestorClock.old C _ _ l k (depth_lt i hi l hl w hw)

#assert_standard_axioms ColdStartV13.V0808GainBookAncestors.bank
#assert_standard_axioms ColdStartV13.V0808GainBookAncestors.last_clock
#assert_standard_axioms ColdStartV13.V0808GainBookAncestors.old_clock
end
end ColdStartV13.V0808GainBookAncestors
