import ColdStartV13.VisitInverseScoreBanks
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
namespace ColdStartV13.VisitNearIdentityClockDiffeo
open Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitInverseScoreBanks
open scoped ContDiff NNReal
noncomputable section
variable {I : Type} [Fintype I]
local notation "W" => V I
local notation "Op" => W→L[ℝ]W
theorem actual_diffeo (P : W→W) (hP : ContDiff ℝ ω P) (hsmall : ∀ z,‖fderiv ℝ P z‖≤1/2) :
    ∃ e : W≃ₜW,(∀ z,e z=z+P z) ∧ ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm := by
  let c : ℝ≥0 := ⟨1/2,by norm_num⟩
  let f := fun z : W=>z+P z
  let L := ContinuousLinearEquiv.refl ℝ W
  have hd := hP.differentiable (by simp)
  have hL : LipschitzWith c P := lipschitzWith_of_nnnorm_fderiv_le hd (fun z=>hsmall z)
  have hh : ApproximatesLinearOn f (L:Op) univ c := by
    intro x _ y _
    change ‖(x+P x)-(y+P y)-(x-y)‖≤_
    rw [show (x+P x)-(y+P y)-(x-y)=P x-P y by abel]
    simpa only [dist_eq_norm] using hL.dist_le_mul x y
  have hC : Subsingleton W ∨ c < ‖(L.symm:Op)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial W with hs|hn
    · exact Or.inl hs
    · let _ := hn
      right
      change c < ‖ContinuousLinearMap.id ℝ W‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id,inv_one]
      exact (show (1/2:ℝ)<1 by norm_num)
  let e := hh.toHomeomorph f hC
  have he : (e:W→W)=f := rfl
  have hsm : ContDiff ℝ ω e := by rw [he];exact contDiff_id.add hP
  refine ⟨e,fun _=>rfl,hsm,contDiff_iff_contDiffAt.mpr ?_⟩
  intro y
  let z := e.symm y
  let K := fderiv ℝ P
  obtain ⟨_,_,hl,hr,_⟩ := inverse_facts K (hP.fderiv_right (by simp)) hsmall
  let u : Opˣ := ⟨A K z,J K z,hl z,hr z⟩
  let der := ContinuousLinearEquiv.ofUnit u
  have hDer : HasFDerivAt e (der:Op) z := (hasFDerivAt_id z).add (hd z).hasFDerivAt
  exact e.toOpenPartialHomeomorph.contDiffAt_symm (f₀':=der) (mem_univ y) hDer hsm.contDiffAt
end
end ColdStartV13.VisitNearIdentityClockDiffeo
#print axioms ColdStartV13.VisitNearIdentityClockDiffeo.actual_diffeo
