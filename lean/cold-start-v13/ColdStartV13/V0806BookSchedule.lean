import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress
import ColdStartV13.VisitStackAuxiliaryFullChronology
import ColdStartV13.VisitCoefficientLocalPiolaChart

namespace ColdStartV13.V0806BookSchedule
open Set
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullChronology (atNode)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.Quadrature (node)
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.VisitCoefficientLocalPiolaChart (times)
noncomputable section
variable {d p h : ℕ}

def tags (i : Clock p) (hi : i∈rootIndices p) :
    (l : List (Clock p))→l.length≤h→List (N p h×Clock p)
  | [],_ => []
  | j::l,hl => (atNode i hi l (by simpa only [List.length_cons,Nat.succ_le_iff] using hl),j)::
      tags i hi l (by simp only [List.length_cons] at hl; omega)

theorem level_lt (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h) :
    ∀k∈tags i hi l hl,k.1.val.1.val<l.length := by
  induction l with
  | nil => simp [tags]
  | cons j l ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact Nat.lt_succ_self _
    · exact (ih (Nat.le_of_succ_le hl) k hk).trans (Nat.lt_succ_self _)

theorem nodup (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h) :
    ((tags i hi l hl).map Prod.fst).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons j l ih =>
    refine List.nodup_cons.mpr ⟨?_,ih (Nat.le_of_succ_le hl)⟩
    intro hw
    obtain ⟨k,hk,e⟩ := List.mem_map.mp hw
    have hn := level_lt i hi l (Nat.le_of_succ_le hl) k hk
    rw [e] at hn
    exact (lt_irrefl _ hn)

def clock (j : Clock p) : Icc (0:ℝ) 1 := ⟨node ((2^p)^2) j,node_mem_unitInterval _ _⟩

theorem clock_eq (hp : 1≤p) (j : Clock p) : times true (clock j)=boxNode (outIndex j) := by
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · exact (last_node p).symm
  · exact (mid_node hp).symm

/-- A single predetermined manuscript clock choice prices all physical
output ancestors at their actual scalar clock times, simultaneously and
independently of the subsequently integrated s,p and raw observations. -/
theorem schedule (C : Data d) (H : C.H=h+1) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length≤h) :
    ∃u : C.ClockChoice, ∀k∈tags i hi l hl,u (root C k.1) (branch C H k.1)=clock k.2 := by
  induction l with
  | nil => exact ⟨fun _ _=>clock i,fun _ hk=>False.elim (List.not_mem_nil hk)⟩
  | cons j l ih =>
    obtain ⟨u,hu⟩ := ih (Nat.le_of_succ_le hl)
    refine ⟨fun r a=>if a.1.val=l.length then clock j else u r a,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact ite_eq_left rfl
    · have hn := level_lt i hi l (Nat.le_of_succ_le hl) k hk
      exact (ite_eq_right hn.ne).trans (hu k hk)

#print axioms clock_eq
#print axioms nodup
#print axioms schedule
end
end ColdStartV13.V0806BookSchedule
