import ColdStartV13.VisitStackAuxiliaryColumnIdentity
import ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthColumn
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitStackAuxiliaryFullLabels ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitStackAuxiliaryRetainKeep ColdStartV13.VisitStackAuxiliaryTreeRestriction
open ColdStartV13.VisitStackAuxiliaryColumnIdentity
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientReadJets (normalizedRead)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {grid height d : ℕ}
local notation "X" => Space d
local notation "n" => physicalCount grid height+VisitStackAuxiliaryFullLabels.size grid height

/-- Compact column of the original coefficient tape at a deterministic observed
length. No resampling from the comparison length law occurs. -/
def column (ζ : Reduction grid (height+1)) (s p : ℝ) : Fin (n+1)→ℝ :=
  observedColumn (spareCompletion (physicalCoeffs ζ s)) (Fin.last _) (precisionGain p)

theorem actual (hg : 1≤grid) (ζ : Reduction grid (height+1))
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := precisionGain p
    let e := full β (retained grid (height+1) ζ s)
    let b := column ζ s p
    let I := select (p:=grid) (h:=height)
    e ∘ I=(fun j=>β*b j) ∧
      (∀ y : ArraySpace (Total grid (height+1)+1) d,
        normalizedRead β e y=(lift (d:=d) b).adjoint (keep I y)) ∧
      ∀ (μ : Measure X) [IsProbabilityMeasure μ],
        ((sourceRetainedJoint μ (axis β e) β).fst).map (keep I)=
          (sourceRetainedJoint μ (lift b) β).fst := by
  intro β e b I
  have hb : 0<β := (precisionGain_bounds hp).1
  have hβ : β^2<1 := by
    change (Real.sqrt (p/(1+p)))^2<1
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),div_lt_one (by linarith)]
    linarith
  have hMs : mass (retained grid (height+1) ζ s)≤1/128 := by
    apply (retained_mass hg ζ s).trans
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2]
  have hMβ : mass (retained grid (height+1) ζ s)≤β^2 :=
    hMs.trans ((by norm_num : (1:ℝ)/128≤10/11).trans (precisionGain_bounds hp).2.1)
  have he : ∑ i,(e i)^2=β^2 := fixed_norm _ _ hMβ
  have hη : mass (physicalCoeffs ζ s)<1 := by rw [physical_mass]; linarith
  have hE : e ∘ I=(fun j=>β*b j) :=
    (same_column ζ s β).trans (observed_full _ hη hb).symm
  have hS : ∀i,i∉Finset.univ.map I→e i=0 := coeff_support ζ s β
  refine ⟨hE,?_,?_⟩
  · intro y
    change β⁻¹ • (lift e).adjoint y=(lift b).adjoint (keep I y)
    rw [read_keep I e hS,ContinuousLinearMap.comp_apply,hE]
    exact VisitStackAuxiliaryBPNativeRawCovector.normalized_lift hb.ne' b (keep I y)
  · intro μ _
    have hAxis : axis (d:=d) β (e ∘ I)=lift b := by
      unfold axis
      rw [hE]
      congr 1
      funext j
      exact mul_div_cancel_left₀ _ hb.ne'
    rw [finite_keep μ I e hS hb hβ he,hAxis]

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthColumn
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthColumn.actual
