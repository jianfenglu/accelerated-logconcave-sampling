import ColdStartV13.VisitCoefficientPhysicalMatrixPrice
import ColdStartV13.VisitCoefficientPhysicalChart
/-! The actual normalized inverse-score matrix is analytic on the entire
input chart. Smoothness follows from the physical diffeomorphism itself. -/
namespace ColdStartV13.VisitCoefficientScoreSmooth
open Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitInverseScoreBanks ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitScoreBlockCoordinates ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.ClockScheduledHstarPrice
open scoped ContDiff
noncomputable section
variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B]
local notation "W" => V (B×I)
local notation "Op" => W→L[ℝ]W

theorem physical (b : B) (r : ℝ) (P : W→W) (e : W≃ₜW) (he : ∀ z,e z=z+P z)
    (hs : ContDiff ℝ ω e) (hsi : ContDiff ℝ ω e.symm) :
    ContDiff ℝ ω (physicalN b r P) := by
  have hP : ContDiff ℝ ω P := by
    have h : P=fun z=>e z-z := funext fun z => by rw [he];abel
    rw [h];exact hs.sub contDiff_id
  let K := fderiv ℝ P
  have hK : ContDiff ℝ ω K := hP.fderiv_right (by simp)
  have had (z : W) : fderiv ℝ e z=A K z := by
    change fderiv ℝ (fun w=>e w) z = _
    rw [funext he]
    exact ((hasFDerivAt_id z).add ((hP.differentiable (by simp) z).hasFDerivAt)).fderiv
  have hu (z : W) : IsUnit (A K z) := by
    let R := fderiv ℝ e.symm (e z)
    have h₁ := ((hsi.differentiable (by simp) (e z)).hasFDerivAt.comp z (hs.differentiable (by simp) z).hasFDerivAt).fderiv
    have h₃ : (⇑e.symm ∘ ⇑e)=id := funext e.symm_apply_apply
    have h₄ : (⇑e ∘ ⇑e.symm)=id := funext e.apply_symm_apply
    rw [h₃,fderiv_id,had] at h₁
    have hr : HasFDerivAt (⇑e) (A K z) (e.symm (e z)) := by
      rw [e.symm_apply_apply,←had];exact (hs.differentiable (by simp) z).hasFDerivAt
    have h₂' := (hr.comp (e z) (hsi.differentiable (by simp) (e z)).hasFDerivAt).fderiv
    rw [h₄,fderiv_id] at h₂'
    exact ⟨⟨A K z,R,h₂'.symm,h₁.symm⟩,rfl⟩
  have hA : ContDiff ℝ ω (A K) := contDiff_const.add hK
  have hJ : ContDiff ℝ ω (J K) := by
    apply contDiff_iff_contDiffAt.mpr;intro z
    obtain ⟨u,hu⟩ := hu z
    have hInv : ContDiffAt ℝ ω Ring.inverse (A K z) := hu ▸ contDiffAt_ringInverse ℝ u
    exact hInv.comp z hA.contDiffAt
  have hE : ContDiff ℝ ω (E₀ K) := hJ.sub contDiff_const
  let adj : Op≃ₗᵢ[ℝ]Op := ContinuousLinearMap.adjoint
  have hcomp : ContDiff ℝ ω (fun z=>((C (ι:=I) b r).comp (E₀ K z)).comp (C b r⁻¹)) :=
    (contDiff_const.clm_comp hE).clm_comp contDiff_const
  exact contDiff_const.clm_comp (adj.toContinuousLinearEquiv.contDiff.comp hcomp)

end
end ColdStartV13.VisitCoefficientScoreSmooth
#print axioms ColdStartV13.VisitCoefficientScoreSmooth.physical
