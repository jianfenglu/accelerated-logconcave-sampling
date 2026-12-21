import ColdStartV13.VisitFullArrayThirdChart

/-! The positive Jacobian multiplier used by the actual full-array
change of variables. Both sides of the bound use the same inverse pair. -/
namespace ColdStartV13.VisitStackJacobianEnvelope
open Set Filter
open scoped Topology NNReal

noncomputable section
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

private theorem uniform_norm_on_ball {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {f : E → F} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C > 0, ∀ x, ‖x‖ ≤ r → ‖f x‖ ≤ C := by
  obtain ⟨x,hx,hMax⟩ := (isCompact_closedBall (0:E) r).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr⟩ hf.norm.continuousOn
  refine ⟨‖f x‖+1,by positivity,fun y hy => ?_⟩
  have h : y ∈ Metric.closedBall (0:E) r := by simpa [Metric.mem_closedBall,dist_zero_right] using hy
  exact (hMax h).trans (le_add_of_nonneg_right zero_le_one)

/-- A true C³ bi-Lipschitz chart has two-sided Jacobian bounds. Its
Jacobian gradient is bounded pointwise by the second inverse-chart
derivative (the determinant derivative is tested only on a fixed compact
operator ball, rather than by dividing by densities). -/
theorem inverse_absdet_bounds (e : S ≃ S) (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    {Kf Ki : NNReal} (hF : LipschitzWith Kf e) (hI : LipschitzWith Ki e.symm) :
    let j := fun y => |(fderiv ℝ e.symm y).det|
    ContDiff ℝ 2 j ∧
      ∃ lo hiJ B : ℝ, 0 < lo ∧ 0 < hiJ ∧ 0 < B ∧ (∀ y, lo ≤ j y ∧ j y ≤ hiJ) ∧
        ∀ y, ‖fderiv ℝ j y‖ ≤ B*‖fderiv ℝ (fderiv ℝ e.symm) y‖ := by
  intro j
  let det := fun T : S →L[ℝ] S => T.det
  have hdet : ContDiff ℝ 2 det := VisitFullArrayChart.determinant_C2
  have hdet' : Continuous (fderiv ℝ det) := hdet.continuous_fderiv (by norm_num)
  obtain ⟨Cf,hCf,hCf'⟩ := uniform_norm_on_ball hdet.continuous Kf.coe_nonneg
  obtain ⟨Ci,hCi,hCi'⟩ := uniform_norm_on_ball hdet.continuous Ki.coe_nonneg
  obtain ⟨B,hB,hB'⟩ := uniform_norm_on_ball (E:=S →L[ℝ] S) (F:=(S →L[ℝ] S) →L[ℝ] ℝ) hdet' Ki.coe_nonneg
  have hD := hi.fderiv_right (m:=2) (by norm_num)
  have hInv (y : S) : det (fderiv ℝ e (e.symm y)) * det (fderiv ℝ e.symm y) = 1 := by
    have h : HasFDerivAt (_root_.id : S → S)
        ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)) y :=
      (((he.differentiable (by norm_num) _).hasFDerivAt.comp y
        (hi.differentiable (by norm_num) y).hasFDerivAt)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => (e.apply_symm_apply t).symm)
    have heq := h.unique (hasFDerivAt_id y)
    dsimp [det,ContinuousLinearMap.det]
    rw [← LinearMap.det_comp]
    change ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)).toLinearMap.det = _
    rw [heq]
    exact LinearMap.det_id
  have hn (y : S) : det (fderiv ℝ e.symm y) ≠ 0 := fun hh => by
    have h := hInv y
    rw [hh,mul_zero] at h
    exact zero_ne_one h
  have hC : ContDiff ℝ 2 (fun y => det (fderiv ℝ e.symm y)) := hdet.comp hD
  have hJ2 : ContDiff ℝ 2 j := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    rcases lt_or_gt_of_ne (hn y) with h | h
    · apply hC.neg.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hC.continuous.continuousAt (Iio_mem_nhds h)] with t ht
      exact abs_of_neg ht
    · apply hC.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hC.continuous.continuousAt (Ioi_mem_nhds h)] with t ht
      exact abs_of_pos ht
  refine ⟨hJ2,Cf⁻¹,Ci,B,inv_pos.mpr hCf,hCi,hB,?_,?_⟩
  · intro y
    have hfy := (he.differentiable (by norm_num) (e.symm y)).hasFDerivAt.le_of_lipschitz hF
    have hiy := (hi.differentiable (by norm_num) y).hasFDerivAt.le_of_lipschitz hI
    refine ⟨?_,by simpa only [j,Real.norm_eq_abs] using hCi' _ hiy⟩
    have h := congrArg abs (hInv y)
    rw [abs_mul,abs_one] at h
    have hF' : |det (fderiv ℝ e (e.symm y))| ≤ Cf := by
      simpa only [Real.norm_eq_abs] using hCf' _ hfy
    have h' := mul_le_mul_of_nonneg_right hF' (abs_nonneg (det (fderiv ℝ e.symm y)))
    rw [h] at h'
    exact (inv_le_iff_one_le_mul₀ hCf).mpr (by simpa only [j,det,mul_comm] using h')
  · intro y
    have hiy := (hi.differentiable (by norm_num) y).hasFDerivAt.le_of_lipschitz hI
    have hComp := ((hdet.differentiable (by norm_num) _).hasFDerivAt.comp y
      (hD.differentiable (by norm_num) y).hasFDerivAt)
    let T := (fderiv ℝ det (fderiv ℝ e.symm y)).comp (fderiv ℝ (fderiv ℝ e.symm) y)
    have hT : ‖T‖ ≤ B*‖fderiv ℝ (fderiv ℝ e.symm) y‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hB' _ hiy) (norm_nonneg _))
    rcases lt_or_gt_of_ne (hn y) with h | h
    · have hJ : HasFDerivAt j (-T) y := hComp.neg.congr_of_eventuallyEq (by
        filter_upwards [hC.continuous.continuousAt (Iio_mem_nhds h)] with t ht
        exact abs_of_neg ht)
      simpa only [hJ.fderiv,norm_neg] using hT
    · have hJ : HasFDerivAt j T y := hComp.congr_of_eventuallyEq (by
        filter_upwards [hC.continuous.continuousAt (Ioi_mem_nhds h)] with t ht
        exact abs_of_pos ht)
      simpa only [hJ.fderiv] using hT

#print axioms inverse_absdet_bounds
end
end ColdStartV13.VisitStackJacobianEnvelope
