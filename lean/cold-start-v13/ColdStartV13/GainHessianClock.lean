import ColdStartV13.GainHessianAxis
import ColdStartV13.GainFirstBounds

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainHessianAxis ColdStartV13.GainMixedForwardClock
open ColdStartV13.GainFirstBounds ColdStartV13.GibbsCurvature ColdStartV13.GainSkewScalar
open ColdStartV13.GaussianSobolev (V)

namespace ColdStartV13.GainHessianClock

noncomputable section

variable {ι : Type*} [Fintype ι]

private local instance : NormedAddCommGroup (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((V ι×V ι)→L[ℝ]V ι) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((V ι×V ι)→L[ℝ]V ι) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((V ι×V ι)→L[ℝ](V ι×V ι)→L[ℝ]V ι) :=
  ContinuousLinearMap.toNormedAddCommGroup

set_option maxHeartbeats 900000 in
/-- Quantitative mixed clock/angle envelope at the actual physical endpoint.
Its two factors are the realized row-coordinate velocity and the realized
Gaussian velocity, without a dimension-dependent pointwise norm estimate. -/
theorem v13_mixed_clock_explicit_bound
    {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (A : ℝ→V ι→V ι→V ι) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x t (A t x w))
      (Icc 0 s) t)
    (x : V ι) (W G : ℝ→V ι) (D : ℝ→ℝ→V ι) {u : ℝ} (W' G' : V ι)
    (hW : HasDerivAt W W' u) (hG : HasDerivAt G G' u)
    (hD : ∀ᶠ v in 𝓝 u, HasDerivAt (D v)
      (-(fderiv ℝ (fun y => A s y (W v)) x) (G v)) 0) :
    ‖deriv (fun v => deriv (D v) 0) u‖ ≤
      ((32*a*r*s/Real.sqrt (1-s^2))*Real.exp (6*a*r^2*s))*‖W'‖*‖G u‖ +
      (r*a*s)*‖G'‖ := by
  let Z := r⁻¹ • x
  let P := fun p : V ι×V ι => A s (r • p.1) p.2
  let B := fun p : V ι×V ι => A s p.1 p.2
  let Gs := fun v => r⁻¹ • G v
  have hss : s ∈ Icc 0 s := right_mem_Icc.mpr hs.le
  have hB : ContDiff ℝ 2 B :=
    v13_axis_path_spatialC2 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA₀ hA s hss
  have hP : ContDiff ℝ 2 P := by
    have hJ : ContDiff ℝ 2 (fun p : V ι×V ι => (r • p.1,p.2)) :=
      by fun_prop
    exact hB.comp hJ
  have hx : r • Z = x := smul_inv_smul₀ hr.ne' x
  have hBlock (w : V ι) : fderiv ℝ (fun y => P (y,w)) Z =
      r • fderiv ℝ (fun y => A s y w) x := by
    have hd : DifferentiableAt ℝ (fun y => A s y w) x := by
      have h' : DifferentiableAt ℝ B (x,w) := hB.differentiable (by norm_num) (x,w)
      change DifferentiableAt ℝ (B ∘ (fun y => (y,w))) x
      exact h'.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w).differentiableAt
    have hL : HasFDerivAt (fun y : V ι => r • y) (r • ContinuousLinearMap.id ℝ (V ι)) Z :=
      (hasFDerivAt_id Z).const_smul r
    have hd' : DifferentiableAt ℝ (fun y => A s y w) (r • Z) := by rwa [hx]
    have hh := (hd'.hasFDerivAt.comp Z hL).fderiv
    change fderiv ℝ ((fun y => A s y w) ∘ (fun y : V ι => r • y)) Z = _
    rw [hh,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id,hx]
  have hDG : ∀ᶠ v in 𝓝 u, HasDerivAt (D v)
      (-(fderiv ℝ (fun y => P (y,W v)) Z) (Gs v)) 0 := by
    filter_upwards [hD] with v hv
    rw [hBlock]
    simpa only [Gs,smul_apply,map_smul,inv_smul_smul₀ hr.ne'] using hv
  have hGs : HasDerivAt Gs (r⁻¹ • G') u := hG.const_smul r⁻¹
  have hMix := mixed_clock_angle_norm P hP Z W Gs D W' _ hW hGs hDG
  have hH := v13_scaled_axis_flow_hessian hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA₀ hA
    s hss (Z,W u)
  have hD₁ := v13_center_read_norm_bound hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA₀ hA
    s hss x (W u)
  have hRi : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  unfold Gs at hMix
  rw [hBlock,norm_smul,norm_smul,Real.norm_of_nonneg hr.le,Real.norm_of_nonneg hRi,
    norm_smul,Real.norm_of_nonneg hRi] at hMix
  refine hMix.trans (add_le_add ?_ ?_)
  · have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH (norm_nonneg W'))
      (mul_nonneg hRi (norm_nonneg (G u)))
    refine h.trans_eq ?_
    field_simp [hr.ne']
  · calc
      r*‖fderiv ℝ (fun y => A s y (W u)) x‖*(r⁻¹*‖G'‖) =
        ‖fderiv ℝ (fun y => A s y (W u)) x‖*‖G'‖ := by field_simp [hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hD₁ (norm_nonneg _)

end
end ColdStartV13.GainHessianClock
