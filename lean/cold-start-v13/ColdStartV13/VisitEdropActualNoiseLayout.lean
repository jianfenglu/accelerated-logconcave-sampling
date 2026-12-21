import ColdStartV13.VisitTerminalFullArrayPack

namespace ColdStartV13.VisitEdropActualNoiseLayout
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitNativeTraceSlots ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitProjectionWeights
noncomputable section
variable {p h : ℕ}

abbrev Old (p h : ℕ) := Fin (actualCount p (h+1))
abbrev Body (p h : ℕ) := Fin (physicalCount p h + size p h)

def retainedOld (i : Fin (physicalCount p h)) : Old p h :=
  ⟨i.val,by have hi := i.isLt; unfold physicalCount actualCount at *; omega⟩

def oldSpare (p h : ℕ) : Old p h :=
  ⟨physicalCount p h,by unfold physicalCount actualCount; omega⟩

def auxOld (i : Fin (size p h)) : Old p h :=
  pickSlot (h+1) (paths p h i)

theorem auxOld_injective : Function.Injective (auxOld (p:=p) (h:=h)) := by
  intro i j he
  have hPos (i : Fin (size p h)) : ∃ v,(paths p h i,v)∈physicalWeights p (h+1) :=
    present ((ord (p:=p) (h:=h)).symm i)
  exact paths_inj p h (picked_val_inj (hPos i) (hPos j) (congrArg Fin.val he))

def body (j : Body p h) : Old p h ⊕ Old p h :=
  Fin.addCases (fun i=>.inl (retainedOld i)) (fun i=>.inr (auxOld i)) j

theorem body_injective : Function.Injective (body (p:=p) (h:=h)) := by
  intro a
  refine Fin.addCases (fun i=>?_) (fun i=>?_) a
  · intro b
    refine Fin.addCases (fun j=>?_) (fun j=>?_) b
    · simp only [body,Fin.addCases_left,Sum.inl.injEq]
      intro he
      have hh := congrArg (fun u : Old p h=>u.val) he
      change i.val=j.val at hh
      exact congrArg (Fin.castAdd (size p h)) (Fin.ext hh)
    · simp [body,Fin.addCases_left,Fin.addCases_right]
  · intro b
    refine Fin.addCases (fun j=>?_) (fun j=>?_) b
    · simp [body,Fin.addCases_left,Fin.addCases_right]
    · simp only [body,Fin.addCases_right,Sum.inr.injEq]
      intro he
      exact congrArg (Fin.natAdd (physicalCount p h)) (auxOld_injective he)

theorem body_not_spare (a : Body p h) :
    body a ≠ .inl (oldSpare p h) := by
  refine Fin.addCases (fun i=>?_) (fun i=>?_) a
  · simp only [body,Fin.addCases_left]
    intro he
    have hh := congrArg (fun u : Old p h=>u.val) (Sum.inl.inj he)
    change i.val=physicalCount p h at hh
    exact i.isLt.ne hh
  · simp [body,Fin.addCases_right]

/-- Gather the actual old canonical ordered physical G coordinates,
the original W at each named path's old index, and the old spare.
No row of the raw process is redrawn or C-law modified. -/
def layoutRead (j : Fin (M p h)) : Old p h ⊕ Old p h :=
  Fin.lastCases (.inl (oldSpare p h)) body j

theorem layoutRead_injective : Function.Injective (layoutRead (p:=p) (h:=h)) := by
  intro a
  refine Fin.lastCases ?_ (fun i=>?_) a
  · intro b
    refine Fin.lastCases ?_ (fun j=>?_) b
    · simp
    · simp only [layoutRead,Fin.lastCases_last,Fin.lastCases_castSucc]
      intro he
      exact False.elim (body_not_spare j he.symm)
  · intro b
    refine Fin.lastCases ?_ (fun j=>?_) b
    · simp only [layoutRead,Fin.lastCases_last,Fin.lastCases_castSucc]
      intro he
      exact False.elim (body_not_spare i he)
    · simp only [layoutRead,Fin.lastCases_castSucc]
      intro he
      exact congrArg Fin.castSucc (body_injective he)

def layout : Fin (M p h) ↪ (Old p h ⊕ Old p h) :=
  ⟨layoutRead,layoutRead_injective⟩

/-- All old coordinates of the original first array occur in the
native layout, including its last spare. -/
def leftSlot (a : Old p h) : Fin (M p h) :=
  if ha : a.val<physicalCount p h then
    (Fin.castAdd (size p h) (⟨a.val,ha⟩ : Fin (physicalCount p h))).castSucc
  else Fin.last (physicalCount p h+size p h)

theorem layout_left (a : Old p h) : layout (leftSlot a)=Sum.inl a := by
  change layoutRead (leftSlot a)=_
  by_cases ha : a.val<physicalCount p h
  · unfold leftSlot
    rw [dite_eq_left ha]
    simp only [layoutRead,Fin.lastCases_castSucc,body,Fin.addCases_left]
    exact congrArg (fun x : Old p h=>(Sum.inl x : Old p h⊕Old p h)) (Fin.ext rfl)
  · have he : a=oldSpare p h := by
      apply Fin.ext
      have hlt := a.isLt
      change a.val<physicalCount p h+1 at hlt
      change a.val=physicalCount p h
      omega
    unfold leftSlot
    rw [dite_eq_right ha]
    simpa only [layoutRead,Fin.lastCases_last] using (congrArg Sum.inl he).symm

def leftEmb : Old p h ↪ Fin (M p h) :=
  ⟨leftSlot,fun _ _ he=>Sum.inl.inj
    (((layout_left _).symm.trans (congrArg layout he)).trans (layout_left _))⟩

theorem outside_left (i : Fin (M p h)) (hi : i∉Finset.univ.map leftEmb) :
    ∃ a,layout i=Sum.inr a := by
  classical
  cases he : layout i with
  | inr a => exact ⟨a,rfl⟩
  | inl a =>
    apply False.elim (hi ?_)
    exact Finset.mem_map.mpr ⟨a,Finset.mem_univ a,
      layout.injective ((layout_left a).trans he.symm)⟩

theorem native_root :
    (layout (p:=p) (h:=h)) (slot none)=Sum.inl (rootSlot p (h+1)) := by
  have h : (slot (p:=p) (h:=h) none)=leftSlot (rootSlot p (h+1)) := by
    unfold leftSlot
    rw [dite_eq_left (show (rootSlot p (h+1)).val<physicalCount p h from Nat.zero_lt_succ _)]
    exact Fin.ext rfl
  rw [h,layout_left]

theorem native_G (w : N p h) :
    layout (slot (some (.inr w)))=Sum.inl (pickSlot (h+1) (key w)) := by
  have he : (slot (some (.inr w)))=leftSlot (pickSlot (h+1) (key w)) := by
    unfold leftSlot
    rw [dite_eq_left (picked_val_lt (present w))]
    exact Fin.ext rfl
  rw [he,layout_left]

theorem native_W (w : N p h) :
    layout (slot (some (.inl w)))=Sum.inr (pickSlot (h+1) (key w)) := by
  have he : (slot (some (.inl w)))=(Fin.natAdd (physicalCount p h) (ord w)).castSucc :=
    Fin.ext rfl
  rw [he]
  change layoutRead (Fin.natAdd (physicalCount p h) (ord w)).castSucc=_
  simp only [layoutRead,Fin.lastCases_castSucc,body,Fin.addCases_right,auxOld,paths,
    Equiv.symm_apply_apply]

end
end ColdStartV13.VisitEdropActualNoiseLayout
#print axioms ColdStartV13.VisitEdropActualNoiseLayout.layoutRead_injective
#print axioms ColdStartV13.VisitEdropActualNoiseLayout.outside_left
#print axioms ColdStartV13.VisitEdropActualNoiseLayout.native_root
#print axioms ColdStartV13.VisitEdropActualNoiseLayout.native_G
#print axioms ColdStartV13.VisitEdropActualNoiseLayout.native_W
