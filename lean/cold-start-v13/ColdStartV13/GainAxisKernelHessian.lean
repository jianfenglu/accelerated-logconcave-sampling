import ColdStartV13.ImplicitRowPathOrderTerms
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ColdStartV13.GainAxisIntegratedHessian
open Filter Set Finset MeasureTheory
open ColdStartV13.ImplicitRowVolterra
noncomputable section

/-- Scalar signed kernel of the retained axis, with clipping of
the row time on the original physical interval. -/
def axisKernel (r s i t : ℝ) : ℝ :=
  let u := (projIcc (0:ℝ) 1 zero_le_one i : ℝ)
  (Icc 0 u).indicator (fun _=>-(r*s)^2*u) t

theorem axisKernel_abs_bound (r s i t : ℝ) : |axisKernel r s i t|≤(r*s)^2 := by
  let u := projIcc (0:ℝ) 1 zero_le_one i
  by_cases ht : t∈Icc (0:ℝ) (u:ℝ)
  · have hh : axisKernel r s i t=-(r*s)^2*(u:ℝ) := by
      unfold axisKernel
      exact indicator_of_mem ht _
    rw [hh,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg u.2.1]
    exact mul_le_of_le_one_right (sq_nonneg _) u.2.2
  · have hh : axisKernel r s i t=0 := by
      unfold axisKernel
      exact indicator_of_notMem ht _
    rw [hh,abs_zero]
    positivity

theorem axisKernel_measurable (r s i : ℝ) : Measurable (axisKernel r s i) :=
  measurable_const.indicator measurableSet_Icc

theorem axisKernel_integrable_restrict (r s i : ℝ) :
    Integrable (axisKernel r s i) (volume.restrict (Icc (0:ℝ) 1)) := by
  apply Integrable.mono_measure _ Measure.restrict_le_self
  unfold axisKernel
  refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
  exact integrableOn_const (hs:=by simp [Real.volume_Icc])

theorem axisKernel_mass_restrict (r s i : ℝ) :
    (∫ t in Icc (0:ℝ) 1, |axisKernel r s i t|)≤(r*s)^2 := by
  calc
    _ ≤ ∫ _ in Icc (0:ℝ) 1,(r*s)^2 :=
      integral_mono (axisKernel_integrable_restrict r s i).abs
        (integrableOn_const (hs:=by simp [Real.volume_Icc]))
        (axisKernel_abs_bound r s i)
    _ = _ := by simp [Measure.real,Measure.restrict_apply,Real.volume_Icc]

/-- Control a signed axis row by the common integrated physical
Hessian reference, with the exact (rs)^2 multiplier. -/
theorem axisKernel_integrated_quadratic {μ : Measure ℝ} (r s i : ℝ) {Q H : ℝ→ℝ}
    (hQ : Integrable Q μ) (hH : Integrable H μ)
    (hQn : ∀ j,0≤Q j) (hDom : ∀ j,Q j≤H j) :
    Integrable (fun j=>|axisKernel r s i j| * Q j) μ ∧
    (∫ j, |axisKernel r s i j| * Q j ∂μ)≤(r*s)^2*∫ j,H j ∂μ := by
  have hi : Integrable (fun j=>|axisKernel r s i j| * Q j) μ := by
    apply (hQ.const_mul ((r*s)^2)).mono'
      (((continuous_abs.measurable.comp (axisKernel_measurable r s i)).aestronglyMeasurable).mul hQ.aestronglyMeasurable)
    filter_upwards with j
    change ‖|axisKernel r s i j| * Q j‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hQn j))]
    exact mul_le_mul_of_nonneg_right (axisKernel_abs_bound r s i j) (hQn j)
  refine ⟨hi,?_⟩
  rw [← integral_const_mul]
  apply integral_mono hi (hH.const_mul _)
  intro j
  exact (mul_le_mul_of_nonneg_right (axisKernel_abs_bound r s i j) (hQn j)).trans
    (mul_le_mul_of_nonneg_left (hDom j) (sq_nonneg _))

end
end ColdStartV13.GainAxisIntegratedHessian

#print axioms ColdStartV13.GainAxisIntegratedHessian.axisKernel_integrated_quadratic
#print axioms ColdStartV13.GainAxisIntegratedHessian.axisKernel_mass_restrict
