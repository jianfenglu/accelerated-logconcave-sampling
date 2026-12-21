import ColdStartV13.BLPairEnergy
import ColdStartV13.ObservationDerivatives
import ColdStartV13.GainFieldLipschitz

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.BLPairEnergy ColdStartV13.ObservationDerivatives
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open private psd_bilinear_sq from ColdStartV13.BLPairEnergy

namespace ColdStartV13.GainHeatHessianOperator

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : NormedAddCommGroup (E→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]E) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 1000000 in
/-- The squared adjoint test of the actual normalized force Hessian is
priced by a times its diagonal Hessian, not a² times ambient dimension. -/
theorem v13_force_hessian_adjoint_energy {U : E→ℝ} {κ a ρ : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (y w : E) :
    let F := scaledPotential U a
    let μ := gibbs F
    ‖ContinuousLinearMap.adjoint (fderiv ℝ (meanForce μ F ρ) y) w‖^2 ≤
      a*smoothHessian μ ρ y w w := by
  intro F μ
  let P := smoothedPotential μ ρ
  let D := fderiv ℝ (meanForce μ F ρ) y
  let B := fderiv ℝ (fderiv ℝ P) y
  let u := ContinuousLinearMap.adjoint D w
  have hUm := hU.differentiable one_ne_zero
  obtain ⟨hPr,hH,_⟩ := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hρ hρ1 hsc hUm hLip x₀ hmode
  let _ : IsProbabilityMeasure μ := hPr
  have hP : ContDiff ℝ 2 P := smoothedPotential_contDiff μ hρ
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hFL := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient hUm hLip (⟨a,ha.le⟩:ℝ≥0)
  have hFZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hE (v : E) : inner ℝ w (D v) = B v w := by
    have hD := (meanForce_hasFDerivAt hF hFL hFZ hρ y).fderiv
    change D = (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B at hD
    rw [hD]
    change inner ℝ w ((toDual ℝ E).symm (B v)) = _
    rw [real_inner_comm,toDual_symm_apply]
  have hS : B u w = ‖u‖^2 := by
    rw [← hE,real_inner_comm]
    exact (D.adjoint_inner_right u w).symm.trans (real_inner_self_eq_norm_sq u)
  have hn (v : E) : 0 ≤ B v v := (show 0 ≤ a/(κ+a)*‖v‖^2 by positivity).trans (hH y v).1
  have hh := psd_bilinear_sq B
    (hP.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq hn u w
  rw [hS] at hh
  have hupper : B u u ≤ a*‖u‖^2 := (hH y u).2
  have hbound := hh.trans (mul_le_mul_of_nonneg_right hupper (hn w))
  change ‖u‖^2 ≤ a*B w w
  by_cases hu : u=0
  · rw [hu,norm_zero,zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg ha.le (hn w)
  · have hpos := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hsign : 0 ≤ ‖u‖^2*(a*B w w-‖u‖^2) := by nlinarith only [hbound]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsign hpos)

end
end ColdStartV13.GainHeatHessianOperator
