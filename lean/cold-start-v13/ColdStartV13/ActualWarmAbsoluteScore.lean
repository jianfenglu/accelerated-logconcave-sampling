import ColdStartV13.RetainedWarmScore
import ColdStartV13.WarmFibreTail
import ColdStartV13.PolynomialMoment
import ColdStartV13.LocalZeroGainExpectation

/-! Exact L² absolute score of the genuine warmed Gaussian fibre,
without an assumption on unsmoothed prior Fisher information. -/
namespace ColdStartV13.ActualWarmAbsoluteScore
open MeasureTheory Filter ProbabilityTheory
open ColdStartV13.WarmClockFibre ColdStartV13.RetainedWarmLikelihood ColdStartV13.RetainedWarmScore
open ColdStartV13.WarmFibreTail ColdStartV13.PolynomialMoment
open ColdStartV13.LocalZeroGainRN ColdStartV13.LocalZeroGainLag ColdStartV13.LocalZeroGainExpectation
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1200000 in
omit [CompleteSpace E] in
theorem actual_warm_score_linear (μ : Measure E) [IsProbabilityMeasure μ] {β c : ℝ}
    (hβ : β^2<1) (y : E) :
    ∃ M : ℝ, 0≤M ∧ ∀ z, ‖fderiv ℝ (warmPotential (ell μ β) y c) z‖ ≤ M*(1+‖z‖) := by
  let U := warmPotential (ell μ β) y c
  obtain ⟨K,hK,hK'⟩ := ell_derivative_growth μ hβ
  let M := 2+|c| *K*(1+‖y‖+|c|)
  have hM : 0≤M := by unfold M; positivity
  have hF (a : E×E) : ‖fderiv ℝ U a‖ ≤ M*(1+‖a‖) := by
    rw [(warmPotential_hasFDerivAt (ell μ β) y c a
      ((ell_contDiff μ hβ).differentiable (by norm_num) _)).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have h₁ : ‖referenceCovector a w‖≤2*‖a‖*‖w‖ := gaussian_covector_bound a w
    have h₂ : ‖relativeScore (ell μ β) y c a w‖≤
        (|c| *K*(1+‖y‖+|c|))*(1+‖a‖)*‖w‖ := by
      have ha : ‖gainRead y c a‖≤‖y‖+|c| *‖a‖ := by
        unfold gainRead
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,Real.norm_eq_abs]
        gcongr
        exact norm_snd_le a
      have hB : 1+‖gainRead y c a‖≤(1+‖y‖+|c|)*(1+‖a‖) := by
        nlinarith only [ha, norm_nonneg a, abs_nonneg c,mul_nonneg (norm_nonneg y) (norm_nonneg a)]
      have e := (fderiv ℝ (ell μ β) (gainRead y c a)).le_opNorm w.2
      change ‖c • fderiv ℝ (ell μ β) (gainRead y c a) w.2‖≤_
      rw [norm_smul,Real.norm_eq_abs]
      calc
        _ ≤ |c| *(‖fderiv ℝ (ell μ β) (gainRead y c a)‖*‖w.2‖) :=
          mul_le_mul_of_nonneg_left e (abs_nonneg _)
        _ ≤ |c| *((K*(1+‖gainRead y c a‖))*‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hK' _) (norm_snd_le w)
            (norm_nonneg _) (by positivity)) (abs_nonneg _)
        _ ≤ |c| *(K*((1+‖y‖+|c|)*(1+‖a‖))*‖w‖) := by gcongr
        _ = _ := by ring
    change ‖referenceCovector a w-relativeScore (ell μ β) y c a w‖≤_
    refine ((norm_sub_le _ _).trans (add_le_add h₁ h₂)).trans ?_
    have ha' : 2*‖a‖*‖w‖≤2*(1+‖a‖)*‖w‖ := by gcongr; linarith
    calc
      _ ≤ 2*(1+‖a‖)*‖w‖ + (|c| * K*(1+‖y‖+|c|))*(1+‖a‖)*‖w‖ :=
        add_le_add ha' le_rfl
      _ = _ := by unfold M; ring

  exact ⟨M,hM,hF⟩

set_option maxHeartbeats 1200000 in
theorem actual_warm_score_memLp (μ : Measure E) [IsProbabilityMeasure μ] {β c : ℝ}
    (hβ : β^2<1) (hc : c^2<1) (y : E) :
    MemLp (fderiv ℝ (warmPotential (ell μ β) y c)) 2 (warm (ell μ β) y c) := by
  let U := warmPotential (ell μ β) y c
  have hMeas := (ell_contDiff μ hβ).continuous.measurable
  obtain ⟨_,hExp⟩ := warm_normalizer_and_exp_moment _ hMeas y hc (ell_upper μ hβ)
  obtain ⟨M,_,hF⟩ := actual_warm_score_linear (c:=c) μ hβ y

  exact memLp_two_of_growth hExp (measurable_fderiv ℝ U).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by simpa only [pow_one] using hF z)

end
end ColdStartV13.ActualWarmAbsoluteScore
