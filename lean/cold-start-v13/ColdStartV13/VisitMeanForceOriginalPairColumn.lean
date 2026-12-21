import ColdStartV13.VisitMeanForceOriginalPairProjection
import ColdStartV13.VisitMeanForceOriginalPairLayout

namespace ColdStartV13.VisitMeanForceOriginalPairColumn
open Set Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitProjectionWeights ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonLengthContinuous ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitMeanForceOriginalPairLayout
open ColdStartV13.VisitMeanForceOriginalPairProjection
noncomputable section
variable {p H : ℕ}

def ones (p H : ℕ) : Reduction p H := fun _=>⟨1,by constructor <;> norm_num⟩

def oldActive (j : Fin (size p H)) : Fin (actualCount p H) :=
  ⟨j.val+1,by change j.val+1<size p H+2; have := j.isLt;omega⟩

theorem original_root (p H : ℕ) (S : ℝ) : directionAtLength p H S (rootSlot p H)=S := rfl

theorem original_active (S : ℝ) (j : Fin (size p H)) :
    directionAtLength p H S (oldActive j)=S*((physicalWeights p H).get j).2 := by
  have hidx : j.val+1<(lengthWeights p H S).length := by
    rw [lengthWeights_count]
    exact (oldActive j).isLt
  have hGet : (lengthWeights p H S)[j.val+1]?=
      some (directionAtLength p H S (oldActive j)) := by
    rw [List.getElem?_eq_getElem hidx]; rfl
  have hCoef : (lengthWeights p H S)[j.val+1]?=some (S*((physicalWeights p H).get j).2) := by
    simp only [lengthWeights,projectionDirection,List.cons_append,List.getElem?_cons_succ,
      List.getElem?_append,List.length_map]
    rw [ite_eq_left j.isLt,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem j.isLt]; rfl
  exact Option.some.inj (hGet.symm.trans hCoef)

theorem mass_ones (p H : ℕ) (S : ℝ) :
    mass (retained p H (ones p H) S)=S^2*(1+
      ((((physicalWeights p H).map Prod.snd).map fun w=>w^2).sum)) := by
  unfold mass retained
  simp only [mul_pow,←Finset.mul_sum]
  congr 1
  rw [bare_sq]
  congr 1
  unfold reduced ones
  simp only [one_mul]
  conv_rhs => rw [←List.ofFn_get (physicalWeights p H),List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  rfl

theorem original_spare (p H : ℕ) (S : ℝ) :
    directionAtLength p H S firstEnd=Real.sqrt (1-mass (retained p H (ones p H) S)) := by
  rw [mass_ones]
  let w := (physicalWeights p H).map Prod.snd
  let c := Real.sqrt (1-S^2*(1+(w.map fun u=>u^2).sum))
  have hlist : lengthWeights p H S=(S::w.map (S * ·))++[c] := by
    unfold lengthWeights projectionDirection
    simp only [w,c,List.cons_append]
  have hInd : (firstEnd (p:=p) (H:=H)).val=(S::w.map (S * ·)).length := by
    simp [firstEnd,w]
  change ((lengthWeights p H S)[(firstEnd (p:=p) (H:=H)).val]'_)=c
  exact List.getElem_of_append hlist hInd.symm

theorem root_layout (p H : ℕ) :
    (layout (p:=p) (H:=H)) (0 : Fin (Total p H)).castSucc=Sum.inl (rootSlot p H) := by
  have hEq : backLeft (rootSlot p H)=(0 : Fin (Total p H)).castSucc := by
    unfold backLeft
    rw [dite_eq_left (show (rootSlot p H).val<size p H+1 from Nat.zero_lt_succ _)]; rfl
  rw [←hEq,layout_left]

theorem active_layout (j : Fin (size p H)) :
    (layout (p:=p) (H:=H)) (Fin.succ (Fin.castAdd (size p H) j)).castSucc=
      Sum.inl (oldActive j) := by
  have hEq : backLeft (oldActive j)=(Fin.succ (Fin.castAdd (size p H) j)).castSucc := by
    unfold backLeft
    rw [dite_eq_left (show (oldActive j).val<size p H+1 from Nat.succ_lt_succ j.isLt)]; rfl
  rw [←hEq,layout_left]

theorem noise_layout (j : Fin (size p H)) :
    ∃ k,(layout (p:=p) (H:=H)) (Fin.succ (Fin.natAdd (size p H) j)).castSucc=Sum.inr k := by
  let a : Fin (Total p H) := Fin.succ (Fin.natAdd (size p H) j)
  change ∃ k,inLayout a.castSucc=Sum.inr k
  have h₀ : ¬a.castSucc.val<size p H+1 := by
    change ¬size p H+j.val+1<size p H+1
    omega
  have h₁ : a.castSucc.val<Total p H := a.isLt
  unfold inLayout
  rw [dite_eq_right h₀,dite_eq_left h₁]
  exact ⟨_,rfl⟩

/-- The padded source's physical gain column is exactly the original
comparison direction under the compiled Gaussian row ordering. -/
theorem actual (p H : ℕ) (S : ℝ) :
    column (layout (p:=p) (H:=H)) (directionAtLength p H S)=
      full 1 (retained p H (ones p H) S) := by
  funext i
  refine Fin.lastCases ?_ (fun a=>?_) i
  · have hSp : (layout (p:=p) (H:=H)) (Fin.last (Total p H))=
        Sum.inl (firstEnd (p:=p) (H:=H)) := by
      change inLayout (Fin.last (Total p H))=_
      unfold inLayout
      rw [dite_eq_right (show ¬(Fin.last (Total p H)).val<size p H+1 by
        change ¬size p H+size p H+1<size p H+1;omega),
        dite_eq_right (show ¬(Fin.last (Total p H)).val<Total p H from lt_irrefl _)]
    unfold column
    rw [hSp,Sum.elim_inl,full,Fin.lastCases_last,one_pow]
    exact original_spare p H S
  · refine Fin.cases ?_ (fun b=>?_) a
    · rw [full,Fin.lastCases_castSucc,retained,bare,Fin.cases_zero,mul_one]
      unfold column
      rw [root_layout p H,Sum.elim_inl,original_root]
    · refine Fin.addCases (fun j=>?_) (fun j=>?_) b
      · let a' : Fin (Total p H) := Fin.succ (Fin.castAdd (size p H) j)
        rw [full,Fin.lastCases_castSucc]
        change column layout (directionAtLength p H S) a'.castSucc=retained p H (ones p H) S a'
        unfold column
        rw [show layout a'.castSucc=Sum.inl (oldActive j) from active_layout j,Sum.elim_inl,
          original_active]
        change S*((physicalWeights p H).get j).2=S*bare p H (ones p H) a'
        have ha' : bare p H (ones p H) a'=((physicalWeights p H).get j).2 := by
          change bare p H (ones p H) (active j)=_
          rw [active_read]
          exact one_mul _
        rw [ha']
      · let a' : Fin (Total p H) := Fin.succ (Fin.natAdd (size p H) j)
        obtain ⟨k,hk⟩ := noise_layout (p:=p) (H:=H) j
        rw [full,Fin.lastCases_castSucc]
        change column layout (directionAtLength p H S) a'.castSucc=retained p H (ones p H) S a'
        unfold column
        rw [show layout a'.castSucc=Sum.inr k from hk,Sum.elim_inr]
        have ha' : bare p H (ones p H) a'=0 := by
          dsimp only [a']
          simp only [bare,Fin.cases_succ,Fin.addCases_right]
        change 0=S*bare p H (ones p H) a'
        rw [ha',mul_zero]

#print axioms mass_ones
#print axioms actual
end
end ColdStartV13.VisitMeanForceOriginalPairColumn
