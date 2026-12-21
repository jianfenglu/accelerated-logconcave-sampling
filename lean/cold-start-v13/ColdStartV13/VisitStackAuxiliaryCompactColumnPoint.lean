import ColdStartV13.VisitStackAuxiliaryCompactColumn

namespace ColdStartV13.VisitStackAuxiliaryCompactColumnPoint
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitStackAuxiliaryFullLabels ColdStartV13.VisitStackAuxiliaryTreeRestriction
open ColdStartV13.VisitStackAuxiliaryColumnIdentity ColdStartV13.VisitStackAuxiliaryCompactColumn
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitActualMixedGainTape
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {p h : ℕ}
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

/-- The bank score column is literally β times the original compact
normalized projection column, not just a law with the same covariance.
This pins exact source derivatives on all compact ports. -/
theorem actual (hp : 1≤p) (ζ : Reduction p (h+1)) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) :
    let len := sampleLength (1/16) g₁ g₂
    let β := precisionGain w
    let eqn := paddedRows_length p (h+1) (Wn p h) g₁ g₂
    let R := fun j=>reduceAt ζ (j.cast eqn)
    let η : Fin (physicalCount p h+Wn p h)→ℝ :=
      fun j=>VisitReducedArrayGainGeometry.reduced (paddedCoeff p (h+1) (Wn p h) g₁ g₂) R (j.cast eqn.symm)
    let b := observedColumn (spareCompletion η) (Fin.last _) β
    let e := full β (retained p (h+1) ζ len)
    e ∘ select (p:=p) (h:=h)=fun i=>β*b i := by
  intro len β eqn R η b e
  have hηe : physicalCoeffs ζ len=η := literal ζ g₁ g₂
  have hs : 0≤len ∧ len≤1/16 := VisitGaussianDirection.sampleLength_small g₁ g₂
  have hMs : mass (retained p (h+1) ζ len)≤1/128 := by
    apply (retained_mass hp ζ len).trans
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2]
  have hη : mass η<1 := by rw [←hηe,physical_mass]; linarith
  exact ((same_column ζ len β).trans (congrArg (full β) hηe)).trans
    (observed_full η hη (precisionGain_bounds hw).1).symm

end
end ColdStartV13.VisitStackAuxiliaryCompactColumnPoint
#print axioms ColdStartV13.VisitStackAuxiliaryCompactColumnPoint.actual
