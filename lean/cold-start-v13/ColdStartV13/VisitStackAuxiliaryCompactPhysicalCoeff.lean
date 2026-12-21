import ColdStartV13.VisitStackAuxiliaryColumnIdentity
import ColdStartV13.VisitActualTraceSlots

namespace ColdStartV13.VisitStackAuxiliaryCompactPhysicalCoeff
open Set Finset Real
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitStackAuxiliaryFullLabels ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitStackAuxiliaryColumnIdentity ColdStartV13.VisitStackAuxiliaryTreeRestriction
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitReducedArrayGainGeometry
noncomputable section
local notation "Tn" => ClockScheduledRetainedColumn.size
local notation "Wn" => VisitStackAuxiliaryFullLabels.size
variable {p h : ℕ}

def ones : Reduction p (h+1) := fun _=>⟨1,by constructor <;> norm_num⟩

theorem physical_literal (g₁ g₂ : ℝ) :
    let len := sampleLength (1/16) g₁ g₂
    let eqn := paddedRows_length p (h+1) (Wn p h) g₁ g₂
    physicalCoeffs (ones (p:=p) (h:=h)) len =
      fun j=>paddedCoeff p (h+1) (Wn p h) g₁ g₂ (j.cast eqn.symm) := by
  intro len eqn
  funext j
  change retained p (h+1) (ones (p:=p) (h:=h)) len (body j)=_
  by_cases hj : j.val<physicalCount p h
  · let L := len :: (physicalWeights p (h+1)).map (fun a=>len*a.2)
    have hL : L.length=physicalCount p h := by simp [L,physicalCount]
    have hLeft : j.val<L.length := hL.symm ▸ hj
    have hApp : j.val<(L ++ List.replicate (Wn p h) (0:ℝ)).length := by
      rw [List.length_append,List.length_replicate]
      omega
    have hList : paddedCoeff p (h+1) (Wn p h) g₁ g₂ (j.cast eqn.symm)=L[j.val]'hLeft := by
      change (L ++ List.replicate (Wn p h) (0:ℝ))[j.val]'hApp=L[j.val]'hLeft
      exact List.getElem_append_left hLeft
    rw [hList]
    by_cases hj0 : j.val=0
    · have hh : body j=(0:Fin (Total p (h+1))) := Fin.ext ((body_phys j hj).trans hj0)
      rw [hh]
      simp [retained,bare,L,hj0]
    · let k : Fin (Tn p (h+1)) := ⟨j.val-1,by
        change j.val<Tn p (h+1)+1 at hj
        omega⟩
      have hks : k.val+1=j.val := by dsimp only [k];omega
      have hk : body j=active k := Fin.ext ((body_phys j hj).trans (show j.val=(active k).val from hks.symm))
      rw [hk]
      simp only [retained,active_read,ClockScheduledRetainedColumn.reduced,ones,one_mul]
      symm
      have he : L[k.val+1]'(by rw [hks,hL]; exact hj)=
          len*((physicalWeights p (h+1)).get k).2 := by
        simp [L]
      simpa only [hks] using he
  · let k : Fin (Wn p h) := ⟨j.val-physicalCount p h,by have := j.isLt;omega⟩
    have he : j=Fin.natAdd (physicalCount p h) k := Fin.ext (by
      dsimp only [k]
      simp only [Fin.val_natAdd]
      omega)
    have hz : paddedCoeff p (h+1) (Wn p h) g₁ g₂ (j.cast eqn.symm)=0 := by
      rw [he]
      exact paddedCoeff_zero_aux (h+1) g₁ g₂ k
    have hB : body j=VisitCoefficientEarlierCenters.noise (tag (auxOf j hj)) := by
      simp only [body,dite_eq_right hj]
    rw [hz,hB]
    simp only [retained,bare,VisitCoefficientEarlierCenters.noise,Fin.cases_succ,Fin.addCases_right,mul_zero]

end
end ColdStartV13.VisitStackAuxiliaryCompactPhysicalCoeff
#print axioms ColdStartV13.VisitStackAuxiliaryCompactPhysicalCoeff.physical_literal
