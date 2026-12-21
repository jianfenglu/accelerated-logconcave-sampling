import ColdStartV13.VisitEdropActualNoiseLayout
import ColdStartV13.VisitEdropActualPhysicalColumn
import ColdStartV13.VisitEdropActualSpareMass
import ColdStartV13.VisitMeanForceOriginalPairProjection

namespace ColdStartV13.VisitEdropActualNoiseColumn
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.VisitEdropActualNoiseLayout
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitMeanForceOriginalPairProjection ColdStartV13.VisitOuterArithmetic
open scoped BigOperators
noncomputable section
variable {p h : ℕ}

def nativeAxis (p h : ℕ) (g₁ g₂ : ℝ) (j : Fin (M p h)) : ℝ :=
  let eqn : (paddedRows p (h+1) (size p h) g₁ g₂).length+1=M p h :=
    congrArg (·+1) (paddedRows_length p (h+1) (size p h) g₁ g₂)
  spareCompletion (paddedCoeff p (h+1) (size p h) g₁ g₂) (j.cast eqn.symm)

theorem same_axis (g₁ g₂ : ℝ) :
    let ζ : Fin (paddedRows p (h+1) (size p h) g₁ g₂).length→ℝ := fun _=>1
    let eqn : (paddedRows p (h+1) (size p h) g₁ g₂).length+1=M p h :=
      congrArg (·+1) (paddedRows_length p (h+1) (size p h) g₁ g₂)
    (fun j : Fin (M p h)=>spareCompletion
      (reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ) (j.cast eqn.symm))=
      nativeAxis p h g₁ g₂ := by
  intro ζ eqn
  have he : reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ =
      paddedCoeff p (h+1) (size p h) g₁ g₂ := funext fun _=>one_mul _
  unfold nativeAxis
  rw [he]

theorem axis_body (g₁ g₂ : ℝ) (j : Body p h) :
    nativeAxis p h g₁ g₂ j.castSucc=paddedCoeff p (h+1) (size p h) g₁ g₂
      (j.cast (paddedRows_length p (h+1) (size p h) g₁ g₂).symm) := by
  unfold nativeAxis
  rw [show j.castSucc.cast (congrArg (·+1) (paddedRows_length p (h+1) (size p h) g₁ g₂)).symm=
    (j.cast (paddedRows_length p (h+1) (size p h) g₁ g₂).symm).castSucc from Fin.ext rfl]
  exact Fin.snoc_castSucc _ _ _

theorem axis_spare (g₁ g₂ : ℝ) :
    nativeAxis p h g₁ g₂ (Fin.last (physicalCount p h+size p h)) =
      Real.sqrt (1-(∑ j,(paddedCoeff p (h+1) (size p h) g₁ g₂ j)^2)) := by
  unfold nativeAxis
  rw [show (Fin.last (physicalCount p h+size p h)).cast
      (congrArg (·+1) (paddedRows_length p (h+1) (size p h) g₁ g₂)).symm =
        Fin.last (paddedRows p (h+1) (size p h) g₁ g₂).length from
    Fin.ext (paddedRows_length p (h+1) (size p h) g₁ g₂).symm]
  exact Fin.snoc_last _ _

/-- The genuine physical rank-one source column of the native entropy
chart equals that of the original two-array sampler under our
literal root/G/W/spare row injection. -/
theorem actual (g₁ g₂ : ℝ) :
    column (layout (p:=p) (h:=h))
      (directionAtLength p (h+1) (sampleLength (1/16) g₁ g₂))=nativeAxis p h g₁ g₂ := by
  let s := sampleLength (1/16) g₁ g₂
  let J := layout (p:=p) (h:=h)
  have hSp : J (Fin.last (physicalCount p h+size p h))=Sum.inl (oldSpare p h) := by
    change layoutRead (Fin.last (physicalCount p h+size p h))=_
    simp only [layoutRead,Fin.lastCases_last]
  have hL (j : Fin (physicalCount p h)) : J (Fin.castAdd (size p h) j).castSucc=
      Sum.inl (retainedOld j) := by
    change layoutRead (Fin.castAdd (size p h) j).castSucc=_
    simp only [layoutRead,Fin.lastCases_castSucc,body,Fin.addCases_left]
  have hR (j : Fin (size p h)) : J (Fin.natAdd (physicalCount p h) j).castSucc=
      Sum.inr (auxOld j) := by
    change layoutRead (Fin.natAdd (physicalCount p h) j).castSucc=_
    simp only [layoutRead,Fin.lastCases_castSucc,body,Fin.addCases_right]
  change column J (directionAtLength p (h+1) s)=_
  funext i
  refine Fin.lastCases ?_ (fun a=>?_) i
  · rw [axis_spare,VisitEdropActualSpareMass.actual]
    unfold column
    rw [hSp,Sum.elim_inl]
    exact VisitMeanForceOriginalPairColumn.original_spare p (h+1) s
  · rw [axis_body]
    refine Fin.addCases (fun j=>?_) (fun j=>?_) a
    · unfold column
      rw [hL,Sum.elim_inl]
      refine Fin.cases ?_ (fun j=>?_) j
      · change directionAtLength p (h+1) s (rootSlot p (h+1))=
          paddedCoeff p (h+1) (size p h) g₁ g₂ ⟨0,by simp [paddedRows]⟩
        rw [VisitMeanForceOriginalPairColumn.original_root,paddedCoeff_initial]
      · change directionAtLength p (h+1) s (VisitMeanForceOriginalPairColumn.oldActive j)=_
        rw [VisitMeanForceOriginalPairColumn.original_active]
        exact (VisitEdropActualPhysicalColumn.coefficient (h:=h) g₁ g₂ j).symm
    · unfold column
      rw [hR,Sum.elim_inr]
      exact (paddedCoeff_zero_aux (h+1) g₁ g₂ j).symm

end
end ColdStartV13.VisitEdropActualNoiseColumn
#print axioms ColdStartV13.VisitEdropActualNoiseColumn.actual
