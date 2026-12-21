import ColdStartV13.VisitStackAuxiliaryCompactPhysicalCoeff
import ColdStartV13.VisitReducedPaddedRows

namespace ColdStartV13.VisitStackAuxiliaryCompactColumn
open Set Finset MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitActualTraceSlots ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitStackAuxiliaryRetainKeep ColdStartV13.VisitStackAuxiliaryTreeRestriction
open ColdStartV13.VisitStackAuxiliaryColumnIdentity ColdStartV13.VisitStackAuxiliaryCompactPhysicalCoeff
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
local notation "Tn" => ClockScheduledRetainedColumn.size
local notation "Wn" => VisitStackAuxiliaryFullLabels.size
variable {p h d : ℕ}
local notation "X" => Space d

/-- Coefficient restrictions for the actual compact W tags, rather
than assuming the number of kept W tags equals the entire table. -/
def reduceAt (ζ : Reduction p (h+1)) (j : Fin (physicalCount p h+Wn p h)) : ℝ :=
  if hj : j.val<physicalCount p h then
    if hj0 : j.val=0 then 1
    else ζ ⟨j.val-1,by change j.val<Tn p (h+1)+1 at hj;omega⟩
  else 1

theorem reduceAt_mem (ζ : Reduction p (h+1)) (j : Fin (physicalCount p h+Wn p h)) :
    reduceAt ζ j∈Icc (0:ℝ) 1 := by
  unfold reduceAt
  split
  · split
    · simp
    · exact Subtype.property _
  · simp

theorem reduced_physical (ζ : Reduction p (h+1)) (len : ℝ) :
    physicalCoeffs ζ len=fun j=>reduceAt ζ j*physicalCoeffs (ones (p:=p) (h:=h)) len j := by
  funext j
  change retained p (h+1) ζ len (body j)=reduceAt ζ j*retained p (h+1) (ones (p:=p) (h:=h)) len (body j)
  by_cases hj : j.val<physicalCount p h
  · by_cases hj0 : j.val=0
    · have hh : body j=(0:Fin (Total p (h+1))) := Fin.ext ((body_phys j hj).trans hj0)
      simp [hh,reduceAt,hj0,retained,bare]
    · let k : Fin (Tn p (h+1)) := ⟨j.val-1,by
        change j.val<Tn p (h+1)+1 at hj
        omega⟩
      have hks : k.val+1=j.val := by dsimp only [k];omega
      have hk : body j=active k := Fin.ext ((body_phys j hj).trans (show j.val=(active k).val from hks.symm))
      rw [hk]
      simp [reduceAt,hj,hj0,retained,active_read,ClockScheduledRetainedColumn.reduced,ones,k,mul_left_comm]
  · have hB : body j=VisitCoefficientEarlierCenters.noise (tag (auxOf j hj)) := by
      simp only [body,dite_eq_right hj]
    rw [hB]
    simp only [retained,bare,VisitCoefficientEarlierCenters.noise,Fin.cases_succ,Fin.addCases_right,mul_zero]

theorem literal (ζ : Reduction p (h+1)) (g₁ g₂ : ℝ) :
    let l := sampleLength (1/16) g₁ g₂
    let eqn := paddedRows_length p (h+1) (Wn p h) g₁ g₂
    let R := fun j=>reduceAt ζ (j.cast eqn)
    physicalCoeffs ζ l=
      fun j=>reduced (paddedCoeff p (h+1) (Wn p h) g₁ g₂) R (j.cast eqn.symm) := by
  intro l eqn R
  rw [reduced_physical,physical_literal (p:=p) (h:=h) g₁ g₂]
  funext j
  unfold VisitReducedArrayGainGeometry.reduced R
  rw [Fin.cast_cast,Fin.cast_eq_self]

/-- The compact native conditional law, on arbitrary genuine reduced
columns, is the actual projection of the canonical coefficient bank.
The physical spare is not recompleted or matched in law afterward. -/
theorem actual (hp : 1≤p) (μ : Measure X) [IsProbabilityMeasure μ]
    (ζ : Reduction p (h+1)) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) :
    let len := sampleLength (1/16) g₁ g₂
    let β := precisionGain w
    let eqn := paddedRows_length p (h+1) (Wn p h) g₁ g₂
    let R := fun j=>reduceAt ζ (j.cast eqn)
    let η : Fin (physicalCount p h+Wn p h)→ℝ :=
      fun j=>reduced (paddedCoeff p (h+1) (Wn p h) g₁ g₂) R (j.cast eqn.symm)
    let b := observedColumn (spareCompletion η) (Fin.last _) β
    let e := full β (retained p (h+1) ζ len)
    ((sourceRetainedJoint μ (axis β e) β).fst).map (keep (select (p:=p) (h:=h)))=
      (sourceRetainedJoint μ (lift b) β).fst := by
  intro len β eqn R η b e
  have hb : 0<β := (precisionGain_bounds hw).1
  have hβ : β^2<1 := by
    change (Real.sqrt (w/(1+w)))^2<1
    have hw₀ : 0≤w/(1+w) := div_nonneg (by linarith) (by linarith)
    rw [Real.sq_sqrt hw₀,div_lt_one (by linarith)]
    linarith
  have hs : 0≤len ∧ len≤1/16 := (VisitGaussianDirection.sampleLength_small g₁ g₂)
  have hMs : mass (retained p (h+1) ζ len)≤1/128 := by
    apply (retained_mass hp ζ len).trans
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2]
  have hMβ : mass (retained p (h+1) ζ len)≤β^2 :=
    hMs.trans ((by norm_num : (1:ℝ)/128≤10/11).trans (precisionGain_bounds hw).2.1)
  have he : ∑ i,(e i)^2=β^2 := fixed_norm _ _ hMβ
  have hηe : physicalCoeffs ζ len=η := literal ζ g₁ g₂
  have hη : mass η<1 := by rw [←hηe,physical_mass]; linarith
  have hAxis : axis (d:=d) β (e ∘ select)=lift b := by
    unfold axis
    rw [show e ∘ select=full β η from (same_column ζ len β).trans (congrArg (full β) hηe)]
    congr 1
    funext j
    have hj := congrFun (observed_full η hη hb) j
    change full β η j/β=b j
    rw [←hj]
    exact mul_div_cancel_left₀ _ hb.ne'
  rw [finite_keep μ select e (coeff_support ζ len β) hb hβ he,hAxis]
end
end ColdStartV13.VisitStackAuxiliaryCompactColumn
#print axioms ColdStartV13.VisitStackAuxiliaryCompactColumn.reduceAt_mem
#print axioms ColdStartV13.VisitStackAuxiliaryCompactColumn.reduced_physical
#print axioms ColdStartV13.VisitStackAuxiliaryCompactColumn.actual
