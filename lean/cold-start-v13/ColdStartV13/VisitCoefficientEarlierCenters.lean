import ColdStartV13.VisitCoefficientPhysicalPath
/-! The actual recursive earlier center, not an unspecified read map, is
unchanged when the current G/W block varies. The spare is never read. -/
namespace ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.VisitController
open ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath
noncomputable section
variable {p H d : ℕ}
def noise (j : Fin (size p H)) : Fin (Total p H) := (Fin.natAdd (size p H) j).succ

theorem read_other (i j : Fin (size p H)) (h : i≠j) (side : Bool) :
    let k := Fin.succ (if side then Fin.natAdd (size p H) i else Fin.castAdd (size p H) i)
    k≠active j ∧ k≠noise j := by
  have hv : i.val≠j.val := fun he => h (Fin.ext he)
  have hi := i.isLt
  have hj := j.isLt
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals constructor <;> intro he <;>
    have hh := congrArg Fin.val he <;>
    simp only [active,noise,Fin.val_succ,Fin.val_castAdd,Fin.val_natAdd] at hh <;> omega

theorem differing_read {A B : Retained p H d} (j : Fin (size p H))
    (hAB : ∀ k,k≠active j→k≠noise j→ readBlock k A=readBlock k B)
    (path : List (Edge p)) (ht : ((physicalWeights p H).get j).1 ≠ path)
    (side : Bool) : readLabel p H d side path A=readLabel p H d side path B := by
  classical
  let n := (pickSlot H path).val-1
  by_cases hn : n<size p H
  · let k : Fin (size p H) := ⟨n,hn⟩
    have hidx : (physicalWeights p H).findIdx (fun z => decide (path=z.1)) < (physicalWeights p H).length := by
      simpa only [n,pickSlot,Nat.add_sub_cancel,size] using hn
    have hz := List.findIdx_getElem (w:=hidx)
    have hkpath : ((physicalWeights p H).get k).1=path :=
      (of_decide_eq_true hz).symm
    have hk : k≠j := fun he => ht (he ▸ hkpath)
    have h := read_other k j hk side
    unfold readLabel
    rw [dite_eq_left hn]
    exact hAB _ h.1 h.2
  · unfold readLabel
    rw [dite_eq_right hn]
    rfl

theorem path_length (i : Clock p) (l : List (Clock p)) :
    (nodePath i l).length=l.length+1 := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [nodePath,ih]

theorem actual_center {q L : ℝ} (F : Frame p q L (Space d)) (X : Space d) (A B : Retained p H d)
    (j : Fin (size p H)) (i : Clock p) (path : List (Clock p))
    (hj : ((physicalWeights p H).get j).1=nodePath i path)
    (hAB : ∀ k,k≠active j→k≠noise j→ readBlock k A=readBlock k B) :
    F.physicalCenter X ((reads p H d).Z A) (fun s => (reads p H d).W s A)
      (fun s => (reads p H d).G s A) i path =
    F.physicalCenter X ((reads p H d).Z B) (fun s => (reads p H d).W s B)
      (fun s => (reads p H d).G s B) i path := by
  have hZ : (reads p H d).Z A=(reads p H d).Z B := by
    apply hAB <;> intro he <;> have hn := congrArg Fin.val he <;> simp [active,noise] at hn
  have haux (l : List (Clock p)) (hl : l.length≤path.length) :
      F.physicalCenter X ((reads p H d).Z A) (fun s => (reads p H d).W s A)
        (fun s => (reads p H d).G s A) i l =
      F.physicalCenter X ((reads p H d).Z B) (fun s => (reads p H d).W s B)
        (fun s => (reads p H d).G s B) i l := by
    induction l with
    | nil => simp only [Frame.physicalCenter,hZ]
    | cons k l ih =>
      have hlt : l.length<path.length := by simpa using hl
      have hn : ((physicalWeights p H).get j).1≠nodePath i l := by
        rw [hj];intro he
        have hh := congrArg List.length he
        simp only [path_length] at hh;omega
      simp only [Frame.physicalCenter]
      rw [ih hlt.le]
      have hW := differing_read j hAB (nodePath i l) hn true
      have hG := differing_read j hAB (nodePath i l) hn false
      exact congrArg₂ (fun w g => F.localSolve _ _ _ _ w g (outIndex k)) hW hG
  exact haux path le_rfl
end
end ColdStartV13.VisitCoefficientEarlierCenters
#print axioms ColdStartV13.VisitCoefficientEarlierCenters.differing_read
#print axioms ColdStartV13.VisitCoefficientEarlierCenters.actual_center
