import ColdStartV13.GainHessianEnergy
import ColdStartV13.GainFirstBounds

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.GainHessianEnergy ColdStartV13.GainFirstBounds ColdStartV13.GainSkewScalar
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.V13PosteriorForce

namespace ColdStartV13.GainSpatialHS

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : NormedAddCommGroup (V ι→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedSpace

private theorem linear_dual_parseval (L : V ι→L[ℝ]ℝ) :
    ‖(toDual ℝ (V ι)).symm L‖^2 = ∑ i : ι, (L (basisDir i))^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine sum_congr rfl (fun i _ => ?_)
  have hcoord : inner ℝ ((toDual ℝ (V ι)).symm L) (basisDir i) =
      ((toDual ℝ (V ι)).symm L).ofLp i := by
    unfold basisDir
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← hcoord,toDual_symm_apply]

theorem bilinear_hs_comp_right_le (B : V ι→L[ℝ]V ι) (T : V ι→L[ℝ]V ι→L[ℝ]ℝ) :
    (∑ i : ι, ∑ j : ι, (T (basisDir i) (B (basisDir j)))^2) ≤
      ‖B‖^2 * ∑ i : ι, ∑ j : ι, (T (basisDir i) (basisDir j))^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let L := T (basisDir i)
  let c := (toDual ℝ (V ι)).symm L
  have hDual : (toDual ℝ (V ι)).symm (L.comp B) = ContinuousLinearMap.adjoint B c := by
    apply (toDual ℝ (V ι)).injective
    ext z
    simp only [LinearIsometryEquiv.apply_symm_apply,ContinuousLinearMap.comp_apply,toDual_apply_apply]
    rw [real_inner_comm,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
    exact toDual_symm_apply.symm
  have hB : ‖ContinuousLinearMap.adjoint B c‖ ≤ ‖B‖*‖c‖ := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using
      (ContinuousLinearMap.adjoint B).le_opNorm c
  change (∑ j : ι, ((L.comp B) (basisDir j))^2) ≤ ‖B‖^2 * ∑ j : ι, (L (basisDir j))^2
  rw [← linear_dual_parseval,← linear_dual_parseval,hDual,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2

set_option maxHeartbeats 900000 in
/-- Actual nonzero gain spatial part of the mixed read: the coefficient of
physical center velocity and vertical Gaussian input has a dimension-free
output-tested Hilbert-Schmidt bound. This statement concerns the spatial
bilinear coefficient, not the radius shear or random center velocity. -/
theorem v13_spatial_mixed_coefficient_hs {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (A : ℝ→V ι→V ι→V ι) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x t (A t x w))
      (Icc 0 s) t)
    (t : ℝ) (ht : t ∈ Icc 0 s) (x w v : V ι) :
    let F := scaledPotential U a
    let ρ := r*Real.sqrt (1-t^2)
    let y := x+(r*t) • A t x w
    let f := meanForce (gibbs F) F ρ
    let D := fderiv ℝ (fderiv ℝ f) y
    let B := ContinuousLinearMap.id ℝ (V ι) +
      (r*t) • fderiv ℝ (fun x' => A t x' w) x
    Real.sqrt (∑ i : ι, ∑ j : ι, (inner ℝ v
      (r • D (basisDir i) (B (basisDir j))))^2) ≤
      (8*a*r/ρ)*(Real.sqrt (observationHessian F ρ y v)/Real.sqrt a) * (1+a*(r*t)^2) := by
  intro F ρ y f D B
  let L := ((ContinuousLinearMap.compL ℝ (V ι) (V ι) ℝ) (innerSL ℝ v)).comp D
  let H := observationHessian F ρ y v
  have hp : 0 < 1-t^2 := by
    nlinarith [mul_pos (show 0 < 1-t by linarith [ht.2.trans_lt hs1])
      (show 0 < 1+t by linarith [ht.1])]
  have hρ : 0 < ρ := mul_pos hr (Real.sqrt_pos.mpr hp)
  have hJ := v13_center_read_norm_bound hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA₀ hA t ht x w
  have hB : ‖B‖ ≤ 1+a*(r*t)^2 := by
    refine (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hr.le ht.1)]
    exact (mul_le_mul_of_nonneg_left hJ (mul_nonneg hr.le ht.1)).trans_eq (by ring)
  have hRaw : Real.sqrt (∑ i : ι, ∑ j : ι, (L (basisDir i) (basisDir j))^2) ≤
      (8*a/ρ)*(Real.sqrt H/Real.sqrt a) :=
    v13_force_hessian_tested_hs hk ha hρ hU hsc hLip x₀ hmode y v
  have hHS := Real.sqrt_le_sqrt (bilinear_hs_comp_right_le B L)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] at hHS
  have hSimp : (∑ i : ι, ∑ j : ι, (inner ℝ v (r • D (basisDir i) (B (basisDir j))))^2) =
      r^2*(∑ i : ι, ∑ j : ι, (L (basisDir i) (B (basisDir j)))^2) := by
    simp_rw [inner_smul_right,mul_pow,Finset.mul_sum]
    rfl
  rw [hSimp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  refine (mul_le_mul_of_nonneg_left hHS hr.le).trans ?_
  have h := mul_le_mul hB hRaw (Real.sqrt_nonneg _) (by positivity : 0 ≤ 1+a*(r*t)^2)
  exact (mul_le_mul_of_nonneg_left h hr.le).trans_eq (by ring)

end
end ColdStartV13.GainSpatialHS
