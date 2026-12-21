import ColdStartV13.VisitStackAuxiliaryFixedLengthColumn
import ColdStartV13.VisitActualMixedArrayDensity

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthIsometry
open Set Finset ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d grid h : ℕ}
local notation "X" => Space d

/-- Isometric normalized read of the deterministic-length compact
original rank-one coefficient, including the true spare. -/
theorem actual (hg : 1≤grid) (ζ : Reduction grid (h+1))
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let Q := lift (d:=d) (column ζ s p)
    Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X := by
  intro Q
  let η := physicalCoeffs ζ s
  let e := spareCompletion η
  let β := precisionGain p
  let j := Fin.last (VisitActualTraceSlots.physicalCount grid h+VisitStackAuxiliaryFullLabels.size grid h)
  have hη : mass η≤1/128 := by
    change mass (physicalCoeffs ζ s)≤1/128
    rw [physical_mass]
    exact (retained_mass hg ζ s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have h₁ : mass η≤1 := hη.trans (by norm_num)
  have hR0 : 0<1-mass η := by linarith
  have he : e j=√(1-mass η) := @Fin.snoc_last _ (fun _=>ℝ) _ η
  have hSp : 0<e j := he ▸ Real.sqrt_pos.2 hR0
  have hRlo : 127/128≤(e j)^2 := by rw [he,Real.sq_sqrt hR0.le];linarith
  obtain ⟨hβ,hβlo,hβhi⟩ := precisionGain_bounds hp
  have hLow : 1-(e j)^2≤β^2 := by dsimp [β];linarith
  obtain ⟨_,hCol⟩ := column_geometry e j β (spareCompletion_unit η h₁) hSp hLow hβhi hβ
  exact lift_isometry _ hCol

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthIsometry
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthIsometry.actual
