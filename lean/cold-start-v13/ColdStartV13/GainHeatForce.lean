import ColdStartV13.GainHeatHessian
import ColdStartV13.GainActualForwardClock

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology Laplacian NNReal
open ColdStartV13.GainHeatHessian ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock
open ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing ColdStartV13.RelativeDeBruijn

namespace ColdStartV13.GainHeatForce

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : NormedAddCommGroup (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]E) := ContinuousLinearMap.toNormedSpace

omit [MeasurableSpace E] [BorelSpace E] in
theorem gradientJacobian_test (V : E→ℝ) (hV : ContDiff ℝ 2 V) (y u v : E) :
    inner ℝ u (fderiv ℝ (gradient V) y v) = hessEntry V u v y := by
  let L := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD := ((hV.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt
  have h := (L.hasFDerivAt.comp y hD).fderiv
  have hE := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp y hD).fderiv
  change inner ℝ u (fderiv ℝ (⇑L ∘ fderiv ℝ V) y v) =
    fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ V) y v
  rw [h,hE]
  change inner ℝ u ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ V) y v)) =
    fderiv ℝ (fderiv ℝ V) y v u
  rw [real_inner_comm,toDual_symm_apply]

set_option maxHeartbeats 900000 in
/-- Hessian entries of the actual normalized posterior force are exactly
those of the smoothed potential, with no generalized derivative axiom. -/
theorem v13_forceJacobian_entry {U : E→ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (y u v : E) :
    let F := scaledPotential U a
    let μ := gibbs F
    inner ℝ u (fderiv ℝ (meanForce μ F r) y v) =
      hessEntry (smoothedPotential μ r) u v y := by
  intro F μ
  have hk' := zero_lt_one.trans_le hk
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have hGL : LipschitzWith K (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  rw [funext (meanForce_eq_gradient_smoothed hF hGL hZ hr)]
  exact gradientJacobian_test _ (smoothedPotential_contDiff μ hr) y u v

set_option maxHeartbeats 1000000 in
/-- Actual radius Hessian PDE for v13 posterior forces. The lower regularity
of the original target causes no loss: the needed joint derivatives are
those of the positive Gaussian smoothing. -/
theorem v13_forceJacobian_radius_heat (basis : OrthonormalBasis ι ℝ E)
    {U : E→ℝ} {κ a r : ℝ} (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (y u v : E) :
    let F := scaledPotential U a
    let μ := gibbs F
    let V := smoothedPotential μ r
    let H := hessEntry V u v
    HasDerivAt (fun b => inner ℝ u (fderiv ℝ (meanForce μ F b) y v))
      (r*((Δ H) y-2*∑ i, (directional V (basis i) y*directional H (basis i) y+
        hessEntry V u (basis i) y*hessEntry V v (basis i) y))) r := by
  intro F μ V H
  have hk' := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  refine (smoothedHessian_radius_heat basis μ hr y u v).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with b hb
  exact v13_forceJacobian_entry hk ha hb hU hsc hLip x₀ hmode y u v

end
end ColdStartV13.GainHeatForce
