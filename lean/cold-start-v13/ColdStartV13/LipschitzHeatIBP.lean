import ColdStartV13.StandardAxiomAudit
import ColdStartV13.BoundedLipschitzMollify
import ColdStartV13.HeatWeakMovingTest

/-! First-order integration by parts against bounded Lipschitz tests.
The smoothing sequence uses the already checked Haar-a.e. convergence
of genuine derivatives; no classical differentiability is assumed for
the Lipschitz test. -/
namespace ColdStartV13.LipschitzHeatIBP
open Set Filter Topology MeasureTheory
open ColdStartV13.BoundedLipschitzMollify ColdStartV13.RelativeDeBruijn
open scoped NNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Bounded Lipschitz version of one directional Haar IBP. It applies to
the positive-time density flux (ρ ∂_v g), whose first directional
derivative is integrable. -/
theorem directional_lipschitz_ibp (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E →ᵇ ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (v : E)
    (hgi : Integrable g μ) (hgdi : Integrable (directional g v) μ) :
    (∫ x, f x*directional g v x ∂μ) = -(∫ x, directional f v x*g x ∂μ) := by
  obtain ⟨F,hc,hB,hL,_,ht,hDt⟩ := exists_smooth_approximation (μ := μ) f hf
  let A := fun n x => F n x*directional g v x
  let B := fun n x => directional (F n) v x*g x
  have hgm : Measurable (directional g v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ g)
  have hAi (n : ℕ) : Integrable (A n) μ := by
    refine (hgdi.norm.const_mul ‖f‖).mono'
      (((hc n).continuous.measurable.mul hgm).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_mul (F n x) (directional g v x)).le.trans
      (mul_le_mul_of_nonneg_right (hB n x) (norm_nonneg _))
  have hBn (n : ℕ) (x : E) : ‖directional (F n) v x‖ ≤ (K:ℝ)*‖v‖ :=
    ((fderiv ℝ (F n) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hL n)) (norm_nonneg _))
  have hBi (n : ℕ) : Integrable (B n) μ := by
    have hM : Measurable (directional (F n) v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ (F n))
    refine (hgi.norm.const_mul ((K:ℝ)*‖v‖)).mono'
      ((hM.mul hg.continuous.measurable).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_mul (directional (F n) v x) (g x)).le.trans
      (mul_le_mul_of_nonneg_right (hBn n x) (norm_nonneg _))
  have hC (n : ℕ) : Integrable (fun x => F n x*g x) μ := by
    refine (hgi.norm.const_mul ‖f‖).mono'
      (((hc n).continuous.measurable.mul hg.continuous.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_mul (F n x) (g x)).le.trans (mul_le_mul_of_nonneg_right (hB n x) (norm_nonneg _))
  have hEdge (n : ℕ) : (∫ x, A n x ∂μ) = -(∫ x, B n x ∂μ) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hBi n) (hAi n) (hC n)
      (fun x _ => (hc n).differentiable (by simp) x) (fun x _ => hg.differentiable_one x)
  have hAlim : Tendsto (fun n => ∫ x, A n x ∂μ) atTop (𝓝 (∫ x, f x*directional g v x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f‖*‖directional g v x‖)
      (fun n => (hAi n).aestronglyMeasurable) (hgdi.norm.const_mul ‖f‖)
      (fun n => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_)
    · exact (norm_mul (F n x) (directional g v x)).le.trans
        (mul_le_mul_of_nonneg_right (hB n x) (norm_nonneg _))
    · exact (ht x).mul tendsto_const_nhds
  have hBlim : Tendsto (fun n => ∫ x, B n x ∂μ) atTop (𝓝 (∫ x, directional f v x*g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ((K:ℝ)*‖v‖)*‖g x‖)
      (fun n => (hBi n).aestronglyMeasurable) (hgi.norm.const_mul ((K:ℝ)*‖v‖))
      (fun n => Filter.Eventually.of_forall fun x => ?_) ?_
    · exact (norm_mul (directional (F n) v x) (g x)).le.trans
        (mul_le_mul_of_nonneg_right (hBn n x) (norm_nonneg _))
    · refine hDt.mono fun x hx => ?_
      exact (((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hx).mul tendsto_const_nhds
  exact tendsto_nhds_unique hAlim (hBlim.neg.congr' (Filter.Eventually.of_forall fun n => (hEdge n).symm))

end
end ColdStartV13.LipschitzHeatIBP

#assert_standard_axioms ColdStartV13.LipschitzHeatIBP.directional_lipschitz_ibp
#print axioms ColdStartV13.LipschitzHeatIBP.directional_lipschitz_ibp
