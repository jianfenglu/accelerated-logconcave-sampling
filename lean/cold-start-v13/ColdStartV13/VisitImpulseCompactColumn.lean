import ColdStartV13.VisitImpulseTreeRestriction
import ColdStartV13.VisitReducedPaddedRows
import ColdStartV13.VisitGainColumnPhysicalSplit
import ColdStartV13.VisitActualMixedGainTape


namespace ColdStartV13.VisitImpulseCompactColumn
open Set Finset Real
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitImpulseKeepLaw
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGainColumnPhysicalSplit
noncomputable section
local notation "Tn" => ClockScheduledRetainedColumn.size
local notation "Wn" => VisitTerminalAllLabels.size

variable {p h : ℕ}

def bodyEmb : Fin (physicalCount p h+Wn p h) ↪ Fin (Total p (h+1)) :=
  ⟨body,body_injective⟩

def physicalCoeffs (ζ : Reduction p (h+1)) (s : ℝ) :
    Fin (physicalCount p h+Wn p h)→ℝ :=
  retained p (h+1) ζ s ∘ body

theorem body_support (ζ : Reduction p (h+1)) (s : ℝ) (j : Fin (Total p (h+1)))
    (hj : j∉Finset.univ.map (bodyEmb (p:=p) (h:=h))) :
    retained p (h+1) ζ s j=0 := by
  have hmiss : j.castSucc∉Finset.univ.map (select (p:=p) (h:=h)) := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨k,_,hk⟩
    induction k using Fin.lastCases with
    | last =>
        rw [select_spare] at hk
        exact Fin.castSucc_ne_last _ hk.symm
    | cast k =>
        apply hj
        refine Finset.mem_map.mpr ⟨k,Finset.mem_univ _,?_⟩
        rw [select_cast] at hk
        exact Fin.castSucc_injective _ hk
  simpa only [full,Fin.lastCases_castSucc] using coeff_support ζ s 1 j.castSucc hmiss

theorem physical_mass (ζ : Reduction p (h+1)) (s : ℝ) :
    mass (physicalCoeffs ζ s)=mass (retained p (h+1) ζ s) := by
  unfold mass physicalCoeffs
  exact square_mass (bodyEmb (p:=p) (h:=h)) (retained p (h+1) ζ s) (body_support ζ s)

theorem same_column (ζ : Reduction p (h+1)) (s β : ℝ) :
    full β (retained p (h+1) ζ s) ∘ select =
      full β (physicalCoeffs ζ s) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [Function.comp_apply,select_spare,full,Fin.lastCases_last,physical_mass]
  | cast j =>
      simp only [Function.comp_apply,select_cast,full,Fin.lastCases_castSucc,physicalCoeffs]

/-- Exact finite momentum coefficient, including the distinguished
spare; no recompletion after dropping a nonzero physical coefficient. -/
theorem observed_full {n : ℕ} (η : Fin n→ℝ) (hη : mass η<1) {β : ℝ} (hb : 0<β) :
    (fun j=>β*observedColumn (spareCompletion η) (Fin.last n) β j)=full β η := by
  have hs : 0<Real.sqrt (1-mass η) := Real.sqrt_pos.mpr (sub_pos.mpr hη)
  funext j
  induction j using Fin.lastCases with
  | last =>
      simp only [observedColumn,full,Fin.lastCases_last,scaledSpare,ite_true,spareGain,
        spareCompletion,Fin.snoc_last]
      change β*((Real.sqrt (β^2-(1-(Real.sqrt (1-mass η))^2))/Real.sqrt (1-mass η))*
        Real.sqrt (1-mass η)/β)=Real.sqrt (β^2-mass η)
      rw [Real.sq_sqrt (sub_nonneg.mpr hη.le),sub_sub_cancel,
        div_mul_cancel₀ _ hs.ne',←mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']
  | cast j =>
      simp only [observedColumn,full,Fin.lastCases_castSucc,scaledSpare,Fin.castSucc_ne_last,
        ite_false,spareCompletion,Fin.snoc_castSucc]
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']

end
end ColdStartV13.VisitImpulseCompactColumn
#print axioms ColdStartV13.VisitImpulseCompactColumn.body_support
#print axioms ColdStartV13.VisitImpulseCompactColumn.same_column
#print axioms ColdStartV13.VisitImpulseCompactColumn.observed_full


namespace ColdStartV13.VisitImpulseCompactPhysicalCoeff
open Set Finset Real
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitImpulseCompactColumn ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitReducedArrayGainGeometry
noncomputable section
local notation "Tn" => ClockScheduledRetainedColumn.size
local notation "Wn" => VisitTerminalAllLabels.size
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
    have hL : L.length=physicalCount p h := by simp [L]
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
      have hk : body j=active k := Fin.ext (by
        rw [body_phys j hj]
        exact hks.symm)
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
    rw [hz]
    simp only [body,dite_eq_right hj,retained,bare,noise,Fin.cases_succ,Fin.addCases_right,mul_zero]

end
end ColdStartV13.VisitImpulseCompactPhysicalCoeff
#print axioms ColdStartV13.VisitImpulseCompactPhysicalCoeff.physical_literal

