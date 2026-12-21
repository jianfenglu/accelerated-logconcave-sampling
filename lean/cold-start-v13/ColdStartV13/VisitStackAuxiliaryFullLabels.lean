import ColdStartV13.VisitActualTraceSlots
import ColdStartV13.VisitNativeTraceSlots
import ColdStartV13.VisitLocalActualRayEnvelope
namespace ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeTraceSlots ColdStartV13.VisitActualTraceSlots
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
noncomputable section
set_option maxHeartbeats 800000
abbrev N (p depth:ℕ) := {w:Ray p depth // w.1.val<depth ∧ w.2.1∈rootIndices p}
theorem label_unique {p:ℕ} (i j:Clock p) (a b:List (Clock p)) (h:nodePath i a=nodePath j b) : i=j ∧ a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨by simpa [nodePath,Fin.ext_iff] using h,rfl⟩
    | cons b bs => simp [nodePath] at h
  | cons t ts ih =>
    cases b with
    | nil => simp [nodePath] at h
    | cons u us =>
      have hh : t.val=u.val ∧ nodePath i ts=nodePath j us := by simpa only [nodePath,List.cons.injEq,Edge.output.injEq] using h
      obtain ⟨hr,hp⟩ := ih us hh.2
      exact ⟨hr,congrArg₂ List.cons (Fin.ext hh.1) hp⟩
def key {p h:ℕ} (x:N p h) := nodePath x.val.2.1 (rayPath x.val)
theorem key_injective {p h:ℕ} : Function.Injective (key : N p h→List (Edge p)) := by
  rintro ⟨⟨a,i,f⟩,ha⟩ ⟨⟨b,j,g⟩,hb⟩ H
  obtain ⟨rfl,ht⟩ := label_unique i j (List.ofFn f) (List.ofFn g) H
  have hab : a.val=b.val := by simpa only [List.length_ofFn] using congrArg List.length ht
  obtain rfl := Fin.ext hab
  obtain rfl := List.ofFn_injective ht
  rfl
def ord {p h:ℕ} := Fintype.equivFin (N p h)
abbrev size (p h:ℕ) := Fintype.card (N p h)
abbrev M (p h:ℕ) := dim p h (size p h)
def paths (p h:ℕ) (i:Fin (size p h)) := key ((ord (p:=p) (h:=h)).symm i)
theorem paths_inj (p h:ℕ) : Function.Injective (paths p h) := key_injective.comp (Equiv.symm (ord (p:=p) (h:=h))).injective
abbrev Ix (p h:ℕ) := Option (Sum (N p h) (N p h))
def slot {p h:ℕ} : Ix p h→Fin (dim p h (size p h))
  | none => 0
  | some (.inl w) => aux h (size p h) (ord w).val (ord w).isLt
  | some (.inr w) => phys h (size p h) (key w)
theorem present {p h:ℕ} (w:N p h) : ∃v,(key w,v)∈ColdStartV13.VisitProjectionWeights.physicalWeights p (h+1) :=
  physical_path_present w.val.2.1 w.property.2 (rayPath w.val) (by simpa only [rayPath,List.length_ofFn] using w.property.1)
theorem slot_inj {p h:ℕ} : Function.Injective (slot (p:=p) (h:=h)) := by
  have h0 : 0<physicalCount p h := Nat.zero_lt_succ _
  have hw (w:N p h) : (slot (some (Sum.inl w))).val=physicalCount p h+(ord w).val := rfl
  have hg (w:N p h) : (slot (some (Sum.inr w))).val=(pickSlot (h+1) (key w)).val := rfl
  have hz : (slot (p:=p) (h:=h) none).val=0 := rfl
  rintro (_|a) (_|b) H
  · rfl
  · cases b with
    | inl b => have hb := congrArg Fin.val H; rw [hz,hw] at hb; omega
    | inr b => have hb := congrArg Fin.val H; rw [hz,hg] at hb; have := picked_val_pos (H:=h+1) (key b); omega
  · cases a with
    | inl a => have ha := congrArg Fin.val H; rw [hz,hw] at ha; omega
    | inr a => have ha := congrArg Fin.val H; rw [hz,hg] at ha; have := picked_val_pos (H:=h+1) (key a); omega
  · cases a with
    | inl a =>
      cases b with
      | inl b =>
        have he := congrArg Fin.val H
        rw [hw,hw] at he
        have h' : a=b := ord.injective (Fin.ext (Nat.add_left_cancel he))
        rw [h']
      | inr b =>
        have he := congrArg Fin.val H
        rw [hw,hg] at he
        have hb : (pickSlot (h+1) (key b)).val<physicalCount p h := picked_val_lt (present b)
        omega
    | inr a =>
      cases b with
      | inl b =>
        have he := congrArg Fin.val H
        rw [hg,hw] at he
        have ha : (pickSlot (h+1) (key a)).val<physicalCount p h := picked_val_lt (present a)
        omega
      | inr b =>
        have he := congrArg Fin.val H
        rw [hg,hg] at he
        exact congrArg (fun w=>some (Sum.inr w)) (key_injective (picked_val_inj (present a) (present b) he))
theorem not_spare {p h:ℕ} (j:Ix p h) : slot j ≠ Fin.last (physicalCount p h+size p h) := by
  intro H
  have he := congrArg Fin.val H
  cases j with
  | none =>
    change 0=physicalCount p h+size p h at he
    have : 0<physicalCount p h := Nat.zero_lt_succ _; omega
  | some j =>
    cases j with
    | inl w =>
      change physicalCount p h+(ord w).val=physicalCount p h+size p h at he
      have hw : (ord w).val<size p h := (ord w).isLt; omega
    | inr w =>
      change (pickSlot (h+1) (key w)).val=physicalCount p h+size p h at he
      have hw : (pickSlot (h+1) (key w)).val<physicalCount p h := picked_val_lt (present w)
      omega
end
end ColdStartV13.VisitStackAuxiliaryFullLabels
#print axioms ColdStartV13.VisitStackAuxiliaryFullLabels.slot_inj
#print axioms ColdStartV13.VisitStackAuxiliaryFullLabels.not_spare
