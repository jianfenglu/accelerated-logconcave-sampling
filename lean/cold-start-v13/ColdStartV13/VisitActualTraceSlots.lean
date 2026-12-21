import ColdStartV13.VisitNativeTraceRead
import ColdStartV13.VisitNativeTraceSlots
namespace ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceSlots
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
noncomputable section
set_option maxHeartbeats 900000

abbrev physicalCount (p depth : ℕ) := (physicalWeights p (depth+1)).length+1
abbrev dim (p depth nw : ℕ) := (physicalCount p depth+nw)+1

def phys {p : ℕ} (depth nw : ℕ) (a : List (Edge p)) : Fin (dim p depth nw) :=
  ⟨(pickSlot (depth+1) a).val,by
    have h := (pickSlot (depth+1) a).isLt
    unfold dim physicalCount actualCount at *
    omega⟩

def aux {p : ℕ} (depth nw t : ℕ) (ht : t < nw) : Fin (dim p depth nw) :=
  ⟨physicalCount p depth+t,by unfold dim; omega⟩

def slots {p : ℕ} (depth nw : ℕ) (i : Clock p) :
    (l : List (Clock p)) → l.length ≤ nw → Slots (dim p depth nw) l.length
  | [],_ => .root 0
  | _::l,h => .next (slots depth nw i l (by simp only [List.length_cons] at h; omega))
    (aux depth nw l.length (by simp only [List.length_cons] at h; omega))
    (phys depth nw (nodePath i l))

theorem mem_slots {p depth nw : ℕ} (i : Clock p) (l : List (Clock p)) (h : l.length ≤ nw)
    (x : Fin (dim p depth nw)) (hx : x ∈ (slots depth nw i l h).rows) :
    x.val=0 ∨ (∃ k < l.length, x.val=physicalCount p depth+k) ∨
      (∃ s : List (Clock p), s.length < l.length ∧ x.val = (pickSlot (depth+1) (nodePath i s)).val) := by
  induction l with
  | nil =>
    have he : x = 0 := List.mem_singleton.mp hx
    exact Or.inl (he ▸ rfl)
  | cons j l ih =>
    change x ∈ _ :: _ :: (slots depth nw i l _).rows at hx
    rcases List.mem_cons.mp hx with h'|hx
    · exact Or.inr (Or.inl ⟨l.length,by simp,h' ▸ rfl⟩)
    rcases List.mem_cons.mp hx with h'|hx
    · exact Or.inr (Or.inr ⟨l,by simp,h' ▸ rfl⟩)
    rcases ih (by simp only [List.length_cons] at h; omega) hx with h₀|⟨k,hk,he⟩|⟨s,hs,he⟩
    · exact Or.inl h₀
    · exact Or.inr (Or.inl ⟨k,by simpa using Nat.lt_succ_of_lt hk,he⟩)
    · exact Or.inr (Or.inr ⟨s,by simpa using Nat.lt_succ_of_lt hs,he⟩)

/-- The spare cannot alias an absent G: every G here occurs in the
manuscript's physical tree at the very depth used by the actual tape. -/
theorem slots_nodup {p depth nw : ℕ} (i : Clock p) (hi : i ∈ rootIndices p)
    (l : List (Clock p)) (hn : l.length ≤ nw) (hd : l.length ≤ depth) : (slots depth nw i l hn).rows.Nodup := by
  induction l with
  | nil => exact List.nodup_singleton _
  | cons j l ih =>
    have hw : l.length<nw := by simpa only [List.length_cons,Nat.succ_le_iff] using hn
    have hh : l.length<depth := by simpa only [List.length_cons,Nat.succ_le_iff] using hd
    let a := aux (p:=p) depth nw l.length hw
    let g := phys depth nw (nodePath i l)
    let rows := (slots depth nw i l hw.le).rows
    change (a::g::rows).Nodup
    have hg : g.val < physicalCount p depth := picked_val_lt (physical_path_present i hi l hh)
    have hval : a.val = physicalCount p depth+l.length := rfl
    have hag : a ≠ g := fun h => by have := congrArg Fin.val h; omega
    have ha : a ∉ rows := by
      intro h
      rcases mem_slots i l hw.le a h with h₀|⟨k,hk,he⟩|⟨s,hs,he⟩
      · have : 0 < physicalCount p depth := Nat.zero_lt_succ _; omega
      · omega
      · have hlt := picked_val_lt (physical_path_present i hi s (hs.trans hh))
        change (pickSlot (depth+1) (nodePath i s)).val < physicalCount p depth at hlt
        omega
    have hgr : g ∉ rows := by
      intro h
      rcases mem_slots i l hw.le g h with h₀|⟨k,hk,he⟩|⟨s,hs,he⟩
      · have hpos : 0 < g.val := picked_val_pos (nodePath i l); omega
      · omega
      · have eq := picked_val_inj (physical_path_present i hi l hh) (physical_path_present i hi s (hs.trans hh)) he
        have len := congrArg List.length eq
        rw [nodePath_length,nodePath_length] at len
        omega
    exact List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim hag ha,
      List.nodup_cons.mpr ⟨hgr,ih hw.le hh.le⟩⟩

def traceLabels {p : ℕ} (i : Clock p) (l : List (Clock p)) (k : Fin l.length) : List (Edge p) :=
  nodePath i (l.drop (l.length-k.val))
theorem traceLabels_injective {p : ℕ} (i : Clock p) (l : List (Clock p)) :
    Function.Injective (traceLabels i l) := by
  intro a b e
  have hh := congrArg List.length e
  simp only [traceLabels,nodePath_length,List.length_drop] at hh
  apply Fin.ext
  omega
end
end ColdStartV13.VisitActualTraceSlots
#print axioms ColdStartV13.VisitActualTraceSlots.slots_nodup