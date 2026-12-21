import AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import ColdStartV13.GibbsCurvature
import ColdStartV13.GaussianGibbsIBP

/-! # Nonnegative directional derivatives are integrable under a Gibbs law

A positive quantile diagonal has no uncontrolled derivative-moment premise:
the value and Gibbs score in L², and a continuous derivative, suffice.
-/
namespace ColdStartV13.PositiveDerivativeIBP

open MeasureTheory Filter Set
open ColdStartV13.GibbsCurvature
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem directional_integrable_of_nonneg {U f : E → ℝ}
    (hU : Differentiable ℝ U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {v : E} (hf : ContDiff ℝ 1 f)
    (hScore : MemLp (fun x => fderiv ℝ U x v) 2 (gibbs U))
    (hf2 : MemLp f 2 (gibbs U))
    (hpos : ∀ x, 0 ≤ fderiv ℝ f x v) :
    Integrable (fun x => fderiv ℝ f x v) (gibbs U) := by
  let μ := gibbs U
  let : IsProbabilityMeasure μ := gibbs_probability hIU
  let a := fun x => fderiv ℝ f x v
  let d := fun x => fderiv ℝ U x v
  let R := fun n : ℕ => (n:ℝ)+1
  let χ : ℕ → E → ℝ := fun n => radialSmoothCutoff (R n)
  have hR (n : ℕ) : 0 < R n := by unfold R; positivity
  have hR1 (n : ℕ) : 1 ≤ R n := by unfold R; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hCut (n : ℕ) : ContDiff ℝ 1 (χ n) :=
    (radialSmoothCutoff_contDiff (hR n)).of_le (by simp)
  have hmem (n : ℕ) (x : E) : χ n x ∈ Icc (0:ℝ) 1 :=
    radialSmoothCutoff_mem_Icc (R n) x
  have ha : Continuous a := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hI (n : ℕ) : Integrable (fun x => χ n x*a x) μ := by
    apply Continuous.integrable_of_hasCompactSupport ((hCut n).continuous.mul ha)
    exact (radialSmoothCutoff_hasCompactSupport (hR n)).mul_right
  obtain ⟨C,hC,hCd⟩ := radialSmoothCutoff_fderiv_bound (E:=E)
  have hχD (n : ℕ) (x : E) : ‖fderiv ℝ (χ n) x‖ ≤ C :=
    (hCd (R n) (hR n) x).trans (div_le_self hC.le (hR1 n))
  have hfI : Integrable f μ := hf2.integrable (by norm_num)
  have hF (n : ℕ) : MemLp (fun x => χ n x*f x) 2 μ := by
    refine hf2.norm.mono' ((hCut n).continuous.mul hf.continuous).aestronglyMeasurable ?_
    filter_upwards with x
    change ‖χ n x*f x‖ ≤ ‖f x‖
    rw [norm_mul,Real.norm_of_nonneg (hmem n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hmem n x).2
  let B := C*‖v‖*(∫ x, ‖f x‖ ∂μ) + ∫ x, ‖d x*f x‖ ∂μ
  have hlim (n : ℕ) : (∫ x, χ n x*a x ∂μ) ≤ B := by
    have hProd (x : E) : fderiv ℝ (fun y => χ n y*f y) x v =
        χ n x*a x+fderiv ℝ (χ n) x v*f x := by
      change fderiv ℝ (χ n * f) x v = _
      rw [(((((hCut n).differentiable_one) x).hasFDerivAt).mul
        ((hf.differentiable_one x).hasFDerivAt)).fderiv]
      simp only [add_apply,smul_apply,smul_eq_mul,a]
      ring
    have hTerm (x : E) : ‖fderiv ℝ (χ n) x v*f x‖ ≤ C*‖v‖*‖f x‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hχD n x) (norm_nonneg v))) (norm_nonneg _)
    have hT : Integrable (fun x => fderiv ℝ (χ n) x v*f x) μ :=
      (hfI.norm.const_mul (C*‖v‖)).mono'
        (((hCut n).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.mul hf.continuous).aestronglyMeasurable
        (Eventually.of_forall hTerm)
    have hProd' := funext hProd
    have hD : Integrable (fun x => fderiv ℝ (fun y => χ n y*f y) x v) μ := by
      rw [hProd']
      exact (hI n).add hT
    have hIBP := GaussianGibbsIBP.integral_fderiv_eq_integral_score_mul U
      (fun x => χ n x*f x) v hU ((hCut n).differentiable_one.mul hf.differentiable_one)
      hIU hScore (hF n) hD
    change (∫ x, fderiv ℝ (fun y => χ n y*f y) x v ∂μ) =
      (∫ x, d x*(χ n x*f x) ∂μ) at hIBP
    rw [hProd',integral_add (hI n) hT] at hIBP
    have hSF : Integrable (fun x => d x*(χ n x*f x)) μ := hScore.integrable_mul (hF n)
    have hSFbound (x : E) : d x*(χ n x*f x) ≤ ‖d x*f x‖ := by
      rw [show d x*(χ n x*f x) = χ n x*(d x*f x) by ring]
      calc
        χ n x*(d x*f x) ≤ χ n x*‖d x*f x‖ :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hmem n x).1
        _ ≤ ‖d x*f x‖ := mul_le_of_le_one_left (norm_nonneg _) (hmem n x).2
    have hB1 : (∫ x, d x*(χ n x*f x) ∂μ) ≤ ∫ x, ‖d x*f x‖ ∂μ :=
      integral_mono_ae hSF (hScore.integrable_mul hf2).norm (Eventually.of_forall hSFbound)
    have hB2 : -(∫ x, fderiv ℝ (χ n) x v*f x ∂μ) ≤ C*‖v‖*(∫ x, ‖f x‖ ∂μ) := by
      rw [← integral_neg,← integral_const_mul]
      refine integral_mono_ae hT.neg (hfI.norm.const_mul _) (Eventually.of_forall fun x => ?_)
      exact (neg_le_abs _).trans (hTerm x)
    unfold B
    change (∫ x, χ n x*a x ∂μ)+(∫ x, fderiv ℝ (χ n) x v*f x ∂μ) =
      (∫ x, d x*(χ n x*f x) ∂μ) at hIBP
    linarith only [hIBP,hB1,hB2]
  have hRt : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hcover : AECover μ atTop (fun n => Metric.ball (0:E) (R n)) := aecover_ball hRt
  refine hcover.integrable_of_integral_bounded_of_nonneg_ae B
    (fun n => ha.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) (R n)) |>.mono_set
      Metric.ball_subset_closedBall) (Eventually.of_forall hpos) ?_
  refine Eventually.of_forall fun n => le_trans ?_ (hlim n)
  have he : (∫ x in Metric.ball (0:E) (R n), a x ∂μ) =
      ∫ x in Metric.ball (0:E) (R n), χ n x*a x ∂μ := by
    apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro x hx
    have hNorm : ‖x‖ ≤ R n := (by simpa [Metric.mem_ball,dist_zero_right] using hx : ‖x‖ < R n).le
    have h1 : χ n x = 1 := radialSmoothCutoff_eq_one_of_norm_le (hR n) hNorm
    change a x = χ n x*a x
    rw [h1,one_mul]
  rw [he]
  exact setIntegral_le_integral (hI n) (Eventually.of_forall fun x => mul_nonneg (hmem n x).1 (hpos x))

end
end ColdStartV13.PositiveDerivativeIBP
