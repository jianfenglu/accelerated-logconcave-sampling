import ColdStartV13.VisitStackAuxiliaryFullLabels
import ColdStartV13.VisitSubarrayCoordinates
import ColdStartV13.VisitCoefficientBlockExtraction
import ColdStartV13.VisitCoefficientEarlierCenters

namespace ColdStartV13.VisitStackAuxiliaryTreeRestriction
open Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitNativeTraceSlots ColdStartV13.VisitActualTraceSlots
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open scoped ENNReal
noncomputable section
local notation "Tn" => ClockScheduledRetainedColumn.size
local notation "Wn" => VisitStackAuxiliaryFullLabels.size
variable {p h d : ℕ}

def tag (w : N p h) : Fin (Tn p (h+1)) :=
  ⟨(pickSlot (h+1) (key w)).val-1,(pickSlot_exact (present w)).choose⟩

theorem tag_injective : Function.Injective (tag (p:=p) (h:=h)) := by
  intro u v he
  have hv := congrArg Fin.val he
  have hu := picked_val_pos (H:=h+1) (key u)
  have hw := picked_val_pos (H:=h+1) (key v)
  apply key_injective
  apply picked_val_inj (present u) (present v)
  change (pickSlot (h+1) (key u)).val-1=(pickSlot (h+1) (key v)).val-1 at hv
  omega

def auxOf (j : Fin (physicalCount p h+Wn p h)) (hj : ¬j.val<physicalCount p h) : N p h :=
  (ord (p:=p) (h:=h)).symm ⟨j.val-physicalCount p h,by
    have hlt : j.val<physicalCount p h+Wn p h := j.isLt
    have hle : physicalCount p h≤j.val := Nat.le_of_not_lt hj
    change j.val-physicalCount p h<Wn p h
    omega⟩

def body (j : Fin (physicalCount p h+Wn p h)) : Fin (Total p (h+1)) :=
  if hj : j.val<physicalCount p h then ⟨j.val,by
    change j.val<Tn p (h+1)+1 at hj
    change j.val<Tn p (h+1)+Tn p (h+1)+1
    omega⟩ else noise (tag (auxOf j hj))

theorem body_phys (j : Fin (physicalCount p h+Wn p h)) (hj : j.val<physicalCount p h) :
    (body j).val=j.val := by simp only [body,dite_eq_left hj]

theorem body_aux (j : Fin (physicalCount p h+Wn p h)) (hj : ¬j.val<physicalCount p h) :
    (body j).val=physicalCount p h+(tag (auxOf j hj)).val := by
  simp only [body,dite_eq_right hj,noise,Fin.val_succ,Fin.val_natAdd]
  change Tn p (h+1)+(tag (auxOf j hj)).val+1=Tn p (h+1)+1+(tag (auxOf j hj)).val
  omega

theorem body_injective : Function.Injective (body (p:=p) (h:=h)) := by
  intro j k he
  have hv := congrArg Fin.val he
  by_cases hj : j.val<physicalCount p h
  · by_cases hk : k.val<physicalCount p h
    · exact Fin.ext (by rwa [body_phys j hj,body_phys k hk] at hv)
    · rw [body_phys j hj,body_aux k hk] at hv
      omega
  · by_cases hk : k.val<physicalCount p h
    · rw [body_aux j hj,body_phys k hk] at hv
      omega
    · rw [body_aux j hj,body_aux k hk] at hv
      have htag : tag (auxOf j hj)=tag (auxOf k hk) := Fin.ext (by omega)
      have hh := (ord (p:=p) (h:=h)).symm.injective (tag_injective htag)
      have hval := congrArg Fin.val hh
      change j.val-physicalCount p h=k.val-physicalCount p h at hval
      exact Fin.ext (by omega)

def selectFn : Fin (M p h) → Fin (Total p (h+1)+1) :=
  Fin.lastCases (Fin.last (Total p (h+1))) (fun j=>(body j).castSucc)

/-- Preserve Z, every physical G, the actual W at each tree vertex,
and the tagged spare, deleting only never-used zero-coefficient W. -/
def select : Fin (M p h) ↪ Fin (Total p (h+1)+1) :=
  ⟨selectFn,by
    intro a b he
    unfold selectFn at he
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at he
        exact False.elim (Fin.castSucc_ne_last _ he.symm)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at he
        exact False.elim (Fin.castSucc_ne_last _ he)
      | cast b =>
        simp only [Fin.lastCases_castSucc] at he
        exact congrArg Fin.castSucc (body_injective (Fin.castSucc_injective _ he))⟩

theorem select_cast (j : Fin (physicalCount p h+Wn p h)) :
    select (p:=p) (h:=h) j.castSucc=(body j).castSucc := by
  change selectFn (p:=p) (h:=h) j.castSucc=_
  rw [selectFn,Fin.lastCases_castSucc]

theorem select_spare : select (p:=p) (h:=h) (Fin.last _) = Fin.last _ := by
  change selectFn (p:=p) (h:=h) (Fin.last _)=_
  rw [selectFn,Fin.lastCases_last]

theorem select_physical (j : Fin (physicalCount p h)) :
    (select (p:=p) (h:=h) ((Fin.castAdd (Wn p h) j).castSucc)).val=j.val := by
  rw [select_cast]
  exact body_phys _ j.isLt

theorem select_actualW (w : N p h) :
    select (p:=p) (h:=h) (slot (some (.inl w)))=(noise (tag w)).castSucc := by
  let j := Fin.natAdd (physicalCount p h) (ord w)
  have hj : (slot (some (.inl w)))=j.castSucc := Fin.ext rfl
  have hn : ¬ j.val<physicalCount p h := by dsimp [j];omega
  have ha : auxOf j hn=w := by
    unfold auxOf
    rw [show (⟨j.val-physicalCount p h,_⟩ : Fin (Wn p h))=ord w by
      apply Fin.ext
      simp [j]]
    exact (ord (p:=p) (h:=h)).symm_apply_apply w
  rw [hj,select_cast]
  simp only [body,dite_eq_right hn,ha]

theorem select_actualG (w : N p h) :
    select (p:=p) (h:=h) (slot (some (.inr w)))=(active (tag w)).castSucc := by
  let j : Fin (physicalCount p h) := ⟨(pickSlot (h+1) (key w)).val,picked_val_lt (present w)⟩
  have hj : (slot (some (.inr w)))=(Fin.castAdd (Wn p h) j).castSucc := Fin.ext rfl
  rw [hj]
  apply Fin.ext
  rw [select_physical]
  have hpos := picked_val_pos (H:=h+1) (key w)
  change (pickSlot (h+1) (key w)).val=(pickSlot (h+1) (key w)).val-1+1
  omega

theorem select_root : select (p:=p) (h:=h) (slot none)=0 := by
  let j : Fin (physicalCount p h) := 0
  have hj : (slot (p:=p) (h:=h) none)=(Fin.castAdd (Wn p h) j).castSucc := Fin.ext rfl
  rw [hj]
  exact Fin.ext (select_physical j)

theorem read_keep_W (w : N p h) (y : ArraySpace (Total p (h+1)+1) d) :
    readBlock (slot (some (.inl w))) (keep (select (p:=p) (h:=h)) y)=
      readBlock (noise (tag w)).castSucc y := by
  ext k
  rw [readBlock_apply,keep_apply,select_actualW,readBlock_apply]

theorem read_keep_G (w : N p h) (y : ArraySpace (Total p (h+1)+1) d) :
    readBlock (slot (some (.inr w))) (keep (select (p:=p) (h:=h)) y)=
      readBlock (active (tag w)).castSucc y := by
  ext k
  rw [readBlock_apply,keep_apply,select_actualG,readBlock_apply]

theorem read_keep_root (y : ArraySpace (Total p (h+1)+1) d) :
    readBlock (slot (p:=p) (h:=h) none) (keep (select (p:=p) (h:=h)) y)=readBlock 0 y := by
  ext k
  rw [readBlock_apply,keep_apply,select_root,readBlock_apply]

theorem read_keep_spare (y : ArraySpace (Total p (h+1)+1) d) :
    readBlock (Fin.last (physicalCount p h+Wn p h)) (keep (select (p:=p) (h:=h)) y)=
      readBlock (Fin.last (Total p (h+1))) y := by
  ext k
  rw [readBlock_apply,keep_apply,select_spare,readBlock_apply]

theorem coeff_support (ζ : Reduction p (h+1)) (s β : ℝ)
    (j : Fin (Total p (h+1)+1)) (hj : j∉Finset.univ.map (select (p:=p) (h:=h))) :
    full β (retained p (h+1) ζ s) j=0 := by
  induction j using Fin.lastCases with
  | last =>
    exact False.elim (hj (Finset.mem_map.mpr ⟨Fin.last _,Finset.mem_univ _,select_spare⟩))
  | cast j =>
    by_cases hphys : j.val<physicalCount p h
    · let k : Fin (physicalCount p h) := ⟨j.val,hphys⟩
      exact False.elim (hj (Finset.mem_map.mpr
        ⟨(Fin.castAdd (Wn p h) k).castSucc,Finset.mem_univ _,Fin.ext (select_physical k)⟩))
    · let n := Tn p (h+1)
      have hlt : j.val<n+n+1 := j.isLt
      have hge : n+1≤j.val := Nat.le_of_not_lt hphys
      let k : Fin n := ⟨j.val-(n+1),by omega⟩
      have hk : noise k=j := by
        apply Fin.ext
        change n+(j.val-(n+1))+1=j.val
        omega
      rw [←hk]
      simp only [full,Fin.lastCases_castSucc,retained,bare,noise,Fin.cases_succ,Fin.addCases_right,mul_zero]

end
end ColdStartV13.VisitStackAuxiliaryTreeRestriction
#print axioms ColdStartV13.VisitStackAuxiliaryTreeRestriction.tag_injective
#print axioms ColdStartV13.VisitStackAuxiliaryTreeRestriction.body_injective
#print axioms ColdStartV13.VisitStackAuxiliaryTreeRestriction.select_actualW
#print axioms ColdStartV13.VisitStackAuxiliaryTreeRestriction.coeff_support

#print axioms ColdStartV13.VisitStackAuxiliaryTreeRestriction.read_keep_W
#print axioms ColdStartV13.VisitStackAuxiliaryTreeRestriction.read_keep_G
#print axioms ColdStartV13.VisitStackAuxiliaryTreeRestriction.read_keep_root
#print axioms ColdStartV13.VisitStackAuxiliaryTreeRestriction.read_keep_spare

