import ColdStartV13.VisitMeanForceGaussianPairRows
import ColdStartV13.ClockScheduledRetainedColumn
import ColdStartV13.ComparisonLengthContinuous
import ColdStartV13.VisitCoefficientPhysicalPath
import ColdStartV13.ScheduledComparisonLaw

namespace ColdStartV13.VisitMeanForceOriginalPairLayout
open Set Finset WithLp MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitMeanForceGaussianPairRows
noncomputable section
variable {p H d : ℕ}

def firstEnd : Fin (actualCount p H) :=
  Fin.last (size p H+1)

def inLayout (a : Fin (Total p H+1)) :
    Fin (actualCount p H)⊕Fin (actualCount p H) :=
  if ha : a.val<size p H+1 then .inl ⟨a.val,by change a.val<size p H+2; omega⟩
  else if hb : a.val<Total p H then
    .inr ⟨a.val-size p H,by
      change a.val-size p H<size p H+2
      change a.val<size p H+size p H+1 at hb
      omega⟩
  else .inl firstEnd

theorem inLayout_injective : Function.Injective (inLayout (p:=p) (H:=H)) := by
  let inv : Fin (actualCount p H)⊕Fin (actualCount p H) → ℕ :=
    Sum.elim (fun a=>if a.val=size p H+1 then Total p H else a.val)
      (fun b=>b.val+size p H)
  have decode (a : Fin (Total p H+1)) : inv (inLayout a)=a.val := by
    have hA := a.isLt
    unfold inLayout
    split_ifs with ha hb
    · change (if a.val=size p H+1 then Total p H else a.val)=a.val
      rw [ite_eq_right (by omega)]
    · change a.val-size p H+size p H=a.val
      omega
    · change (if (firstEnd (p:=p) (H:=H)).val=size p H+1 then Total p H
        else (firstEnd (p:=p) (H:=H)).val)=a.val
      rw [ite_eq_left (show (firstEnd (p:=p) (H:=H)).val=size p H+1 from rfl)]
      omega
  intro a b h
  exact Fin.ext ((decode a).symm.trans ((congrArg inv h).trans (decode b)))

def layout : Fin (Total p H+1) ↪ (Fin (actualCount p H)⊕Fin (actualCount p H)) :=
  ⟨inLayout,inLayout_injective⟩

def packPair (z : ArraySpace (actualCount p H) d × ArraySpace (actualCount p H) d) :
    ArraySpace (Total p H+1) d := gather layout z

theorem packPair_measurable :
    Measurable (packPair (p:=p) (H:=H) (d:=d)) := gather_measurable layout

theorem packPair_standard :
    (ScheduledComparisonLaw.baseLaw p H d).map packPair=stdGaussian (ArraySpace (Total p H+1) d) := by
  exact VisitMeanForceGaussianPairRows.actual layout

def backLeft (j : Fin (actualCount p H)) : Fin (Total p H+1) :=
  if hj : j.val<size p H+1 then ⟨j.val,by unfold Total;omega⟩ else Fin.last (Total p H)

theorem layout_left (j : Fin (actualCount p H)) : layout (backLeft j)=Sum.inl j := by
  unfold layout
  change inLayout (backLeft j)=Sum.inl j
  unfold backLeft
  split_ifs with hj
  · unfold inLayout
    simp only [dite_eq_left hj]
  · unfold inLayout firstEnd
    rw [dite_eq_right (by simp only [Fin.val_last]; unfold Total;omega)]
    rw [dite_eq_right (by simp only [Fin.val_last];omega)]
    congr 1
    apply Fin.ext
    simp only [Fin.val_last]
    have h : j.val<size p H+2 := j.isLt
    omega

def leftEmb : Fin (actualCount p H) ↪ Fin (Total p H+1) :=
  ⟨backLeft,fun a b h=>Sum.inl.inj ((layout_left a).symm.trans ((congrArg layout h).trans (layout_left b)))⟩

theorem outside_left (a : Fin (Total p H+1)) (ha : a∉Finset.univ.map (leftEmb (p:=p) (H:=H))) :
    ∃ k,layout a=Sum.inr k := by
  cases hc : layout a with
  | inl j =>
    exfalso
    apply ha
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,layout.injective ((layout_left j).trans hc.symm)⟩
  | inr j => exact ⟨j,rfl⟩

#print axioms inLayout_injective
#print axioms packPair_standard
#print axioms layout_left
#print axioms outside_left
end
end ColdStartV13.VisitMeanForceOriginalPairLayout
