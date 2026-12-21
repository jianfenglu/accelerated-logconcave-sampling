import ColdStartV13.InitialBlockJacobian
import Mathlib.Topology.Order.IntermediateValue

/-! The strictly positive orientation of the source initial block.
This matches the manuscript's logarithm of det, not merely its absolute value. -/
namespace ColdStartV13.InitialBlockOrientation
open Set
open ColdStartV13.InitialBlockCoordinates ColdStartV13.InitialBlockJacobian
open ColdStartV13.ComparisonTableTree
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L : ℝ}

theorem det_near_identity_positive (D : E→L[ℝ] E) (hD : ‖D‖<1) :
    0<(1-D).det := by
  let g : ℝ→ℝ := fun t => (1-t • D).det
  have hg : Continuous g := ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have h0 : g 0 = 1 := by
    unfold g
    rw [zero_smul,sub_zero]
    exact LinearMap.det_id
  have h1 : g 1 = (1-D).det := by simp [g]
  have hNonzero (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : g t ≠ 0 := by
    have hB : ‖t • D‖<1 := by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg D) ht.2).trans_lt hD
    let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit (isUnit_one_sub_of_norm_lt_one hB).unit
    have he : (e : E→L[ℝ] E)=1-t • D := (isUnit_one_sub_of_norm_lt_one hB).unit_spec
    unfold g
    rw [← he]
    exact e.toLinearEquiv.isUnit_det'.ne_zero
  by_contra! h
  have hz : (0:ℝ) ∈ Icc (g 1) (g 0) := ⟨h1.symm ▸ h, h0.symm ▸ zero_le_one⟩
  obtain ⟨t,ht,hEq⟩ := (intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) hg.continuousOn) hz
  exact hNonzero t ht hEq

theorem initialBlock_det_positive (F : Frame p q L E) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹ < 1)
    (hF : ∀ r : ℝ, 0<r → r≤1 → ContDiff ℝ 1 (F.force r)) (x z : E) :
    0<(fderiv ℝ (fun z => initialBlock F (x,z)) z).det := by
  let R := fun z : E => rootCorrection F (x,z)
  have hC : ContDiff ℝ 1 R := (rootCorrection_contDiff F hF one_ne_zero).comp
    (contDiff_const.prodMk contDiff_id)
  have hL : LipschitzWith (F.lip*(1-F.lip*F.rootBound)⁻¹) R := by
    change LipschitzWith _ (rootCorrection F ∘ fun z : E => (x,z))
    simpa using (rootCorrection_lipschitz F hp).comp ((LipschitzWith.const x).prodMk LipschitzWith.id)
  have hN := ((hC.differentiable one_ne_zero z).hasFDerivAt.le_of_lipschitz hL).trans_lt
    (show (↑(F.lip*(1-F.lip*F.rootBound)⁻¹):ℝ)<1 by exact_mod_cast hsmall)
  rw [initialBlock_fibre_derivative_eq F hF]
  exact det_near_identity_positive _ hN

end
end ColdStartV13.InitialBlockOrientation

