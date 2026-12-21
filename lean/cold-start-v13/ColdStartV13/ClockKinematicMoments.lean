import ColdStartV13.ClockWeightedPair
import ColdStartV13.PolynomialMoment

/-! Explicit integrability prices for the four first-Jacobian terms of
the clock, with exponential-square measure instead of a list of ad hoc
integrability premises. -/
namespace ColdStartV13.ClockKinematicMoments
open MeasureTheory Filter
open ColdStartV13.ClockWeightedPair ColdStartV13.ClockDifferentiatedExpectation
open ColdStartV13.PolynomialMoment ColdStartV13.ExponentialSquareMoment
open scoped ContDiff
noncomputable section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B]

omit [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] in
theorem pull_derivative_bound {M : B→B→L[ℝ]B} {v : B→B} {z : B}
    (hM : DifferentiableAt ℝ M z) (hv : DifferentiableAt ℝ v z) :
    ‖fderiv ℝ (pull M v) z‖≤‖M z‖*‖fderiv ℝ v z‖+‖fderiv ℝ M z‖*‖v z‖ := by
  change ‖fderiv ℝ (fun y => M y (v y)) z‖≤_
  rw [fderiv_clm_apply hM hv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  change ‖M z (fderiv ℝ v z w) + fderiv ℝ M z w (v z)‖≤_
  have h₁ : ‖M z (fderiv ℝ v z w)‖≤‖M z‖*(‖fderiv ℝ v z‖*‖w‖) :=
    ((M z).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((fderiv ℝ v z).le_opNorm _) (norm_nonneg _))
  have h₂ : ‖fderiv ℝ M z w (v z)‖≤(‖fderiv ℝ M z‖*‖w‖)*‖v z‖ :=
    ((fderiv ℝ M z w).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((fderiv ℝ M z).le_opNorm _) (norm_nonneg _))
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

set_option maxHeartbeats 900000 in
theorem first_clock_integrable (μ : Measure B) (hμ : HasMoment μ)
    (Φ v : B→B) (W : B→ℝ) (M : B→B→L[ℝ]B)
    (hΦ : Continuous Φ) (hv : Differentiable ℝ v) (hM : Differentiable ℝ M)
    {C : ℝ} (hC : 0≤C)
    (hΦN : ∀ z, ‖Φ z‖≤C*(1+‖z‖)) (hvN : ∀ z, ‖v z‖≤C*(1+‖z‖))
    (hvD : ∀ z, ‖fderiv ℝ v z‖≤C) (hMN : ∀ z, ‖M z‖≤C) (hMD : ∀ z, ‖fderiv ℝ M z‖≤C)
    (hW : ∀ z, ‖fderiv ℝ W z‖≤C*(1+‖z‖)) :
    MemLp (pull M v) 2 μ ∧
      Integrable (fun z => ‖fderiv ℝ (pull M v) z‖) μ ∧
      Integrable (traceVelocity M v) μ ∧
      Integrable (fun z => fderiv ℝ W (Φ z) (v z)) μ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine memLp_two_of_growth hμ (hM.continuous.clm_apply hv.continuous).aestronglyMeasurable 1
      (C:=C*C) (Eventually.of_forall fun z=>?_ )
    rw [pow_one]
    exact ((M z).le_opNorm (v z)).trans ((mul_le_mul (hMN z) (hvN z) (norm_nonneg _) hC).trans_eq (by ring))
  · refine integrable_of_growth hμ ((measurable_fderiv ℝ (pull M v)).norm.aestronglyMeasurable) 1
      (C:=2*C*C) (Eventually.of_forall fun z=>?_ )
    rw [Real.norm_of_nonneg (norm_nonneg _),pow_one]
    have ht := pull_derivative_bound (hM z) (hv z)
    have h1 := mul_le_mul (hMN z) (hvD z) (norm_nonneg _) hC
    have h2 := mul_le_mul (hMD z) (hvN z) (norm_nonneg _) hC
    nlinarith only [ht,h1,h2,mul_nonneg (sq_nonneg C) (norm_nonneg z)]
  · have hm := (traceCLM (E:=B)).continuous.measurable.comp
      ((isBoundedBilinearMap_comp (𝕜:=ℝ) (E:=B) (F:=B) (G:=B)).continuous.measurable.comp
        (hM.continuous.measurable.prodMk (measurable_fderiv ℝ v)))
    refine integrable_of_growth hμ hm.aestronglyMeasurable 0
      (C:=‖traceCLM (E:=B)‖*(C*C)) (Eventually.of_forall fun z=>?_ )
    rw [pow_zero,mul_one,Real.norm_eq_abs,traceVelocity]
    refine (trace_abs_bound _).trans (mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg (traceCLM (E:=B))))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hMN z) (hvD z) (norm_nonneg _) hC)
  · have hm := (isBoundedBilinearMap_apply (𝕜:=ℝ) (E:=B) (F:=ℝ)).continuous.measurable.comp
      (((measurable_fderiv ℝ W).comp hΦ.measurable).prodMk hv.continuous.measurable)
    refine integrable_of_growth hμ hm.aestronglyMeasurable 2 (C:=C*C*(1+C))
      (Eventually.of_forall fun z=>?_ )
    have hh : 1+‖Φ z‖≤(1+C)*(1+‖z‖) := by
      nlinarith only [hΦN z,norm_nonneg z]
    have h1 := mul_le_mul_of_nonneg_left hh hC
    calc
      _ ≤ ‖fderiv ℝ W (Φ z)‖*‖v z‖ := (fderiv ℝ W (Φ z)).le_opNorm _
      _ ≤ (C*((1+C)*(1+‖z‖)))*(C*(1+‖z‖)) :=
        mul_le_mul ((hW (Φ z)).trans h1) (hvN z) (norm_nonneg _) (by positivity)
      _ = _ := by ring

end
end ColdStartV13.ClockKinematicMoments
