import ColdStartV13.GibbsCurvature
import AutoSamplingTheory.TechnicalLemmas.FunctionalInequalities.GibbsC1Poincare
import Mathlib.Probability.Moments.Variance

/-!
# Poincare for the actual Gibbs law in v13

The sharp smooth-case estimate is the already checked scoped Samplinglib
Gibbs Poincare theorem. The adapter uses the actual normalized Gibbs law
and canonical Mathlib variance. It transfers the estimate through smooth
approximations preserving the curvature constant, by honest weighted
dominated convergence. No analytic inequality is assumed.
-/

namespace ColdStartV13.GibbsPoincare

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.CurvatureBridge ColdStartV13.GibbsCurvature
open AutoSamplingTheory.TechnicalLemmas.FunctionalInequalities
open scoped Topology ProbabilityTheory ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Denominator convention, explicitly normalized with the true partition. -/
theorem integral_gibbs_eq_normalized (W f : E → ℝ) :
    (∫ x, f x ∂(gibbs W)) =
      (∫ x, Real.exp (-W x) * f x ∂(volume : Measure E)) / partition W := by
  rw [gibbs, integral_tilted, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (Real.exp (-W x) / partition W) * f x = Real.exp (-W x) * f x / partition W
  ring

private theorem weighted_integrable_le {W B f : E → ℝ} (hW : Continuous W) (hf : Continuous f)
    (hle : ∀ x, B x ≤ W x)
    (hInt : Integrable (fun x => Real.exp (-B x) * f x) (volume : Measure E)) :
    Integrable (fun x => Real.exp (-W x) * f x) (volume : Measure E) := by
  refine hInt.norm.mono' (hW.neg.rexp.mul hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hle x))) (norm_nonneg _)

private theorem gibbs_integrable_le {W B f : E → ℝ} (hW : Continuous W) (hf : Continuous f)
    (hle : ∀ x, B x ≤ W x)
    (hB : Integrable (fun x => Real.exp (-B x)) (volume : Measure E))
    (hInt : Integrable f (gibbs B)) : Integrable f (gibbs W) := by
  have hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E) := by
    simpa using weighted_integrable_le (f:=fun _ => 1) hW continuous_const hle (by simpa using hB)
  apply (integrable_tilted_iff hIW f).mpr
  apply weighted_integrable_le hW hf hle
  simpa only [smul_eq_mul] using (integrable_tilted_iff hB f).mp hInt

private theorem weighted_integral_tendsto {W B f : E → ℝ} {u : ℕ → E → ℝ}
    (hf : Continuous f) (hu : ∀ n, Continuous (u n)) (hBu : ∀ n x, B x ≤ u n x)
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (W x)))
    (hInt : Integrable (fun x => Real.exp (-B x) * f x) (volume : Measure E)) :
    Tendsto (fun n => ∫ x, Real.exp (-u n x) * f x ∂(volume : Measure E)) atTop
      (𝓝 (∫ x, Real.exp (-W x) * f x ∂(volume : Measure E))) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖Real.exp (-B x) * f x‖)
    (fun n => ((hu n).neg.rexp.mul hf).aestronglyMeasurable) hInt.norm
    (fun n => Filter.Eventually.of_forall fun x => ?_)
    (Filter.Eventually.of_forall fun x => ?_)
  · rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hBu n x))) (norm_nonneg _)
  · exact ((Real.continuous_exp.tendsto _).comp (ht x).neg).mul_const (f x)

/-- Convergence of actual normalized Gibbs integrals under a common
unnormalized majorant. The test may be unbounded. -/
theorem integral_gibbs_tendsto {W B f : E → ℝ} {u : ℕ → E → ℝ}
    (hf : Continuous f) (hu : ∀ n, Continuous (u n)) (hBu : ∀ n x, B x ≤ u n x)
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (W x)))
    (hB : Integrable (fun x => Real.exp (-B x)) (volume : Measure E))
    (hInt : Integrable f (gibbs B)) (hZ : 0 < partition W) :
    Tendsto (fun n => ∫ x, f x ∂(gibbs (u n))) atTop (𝓝 (∫ x, f x ∂(gibbs W))) := by
  have hw : Integrable (fun x => Real.exp (-B x) * f x) (volume : Measure E) := by
    simpa only [smul_eq_mul] using (integrable_tilted_iff hB f).mp hInt
  have hnum := weighted_integral_tendsto hf hu hBu ht hw
  have hden : Tendsto (fun n => partition (u n)) atTop (𝓝 (partition W)) := by
    simpa only [mul_one, partition] using
      weighted_integral_tendsto (f:=fun _ => 1) continuous_const hu hBu ht (by simpa using hB)
  simp_rw [integral_gibbs_eq_normalized]
  exact hnum.div hden hZ.ne'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_gradient_c1 [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem memLp2_gibbs_of_le {W B : E → ℝ} {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hW : Continuous W) (hf : Continuous f) (hle : ∀ x, B x ≤ W x)
    (hB : Integrable (fun x => Real.exp (-B x)) (volume : Measure E))
    (hInt : MemLp f 2 (gibbs B)) : MemLp f 2 (gibbs W) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact gibbs_integrable_le hW (hf.norm.pow 2) hle hB
    ((memLp_two_iff_integrable_sq_norm hInt.aestronglyMeasurable).mp hInt)

/-- Smooth compatibility adapter: identical Gibbs law and gradients,
but uses canonical probability variance and the manuscript normalization. -/
theorem gibbs_poincare_smooth [CompleteSpace E] {W f : E → ℝ} {m M : ℝ}
    (hW : ContDiff ℝ 2 W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hm : 0 < m) (hmM : m ≤ M) (hH : HessianBounds W m M)
    (hf : ContDiff ℝ 1 f) (hF : MemLp f 2 (gibbs W)) (hDF : MemLp (gradient f) 2 (gibbs W)) :
    m * variance f (gibbs W) ≤ ∫ x, ‖gradient f x‖^2 ∂(gibbs W) := by
  have h := (GibbsC1Poincare.gibbs_c1_variance_poincare W hW hIW
    (partition_pos hW.continuous hIW) m M hm hmM
    (fun x a => (hH x a).1) (fun x a => (hH x a).2) f hf hF hDF).2
  rw [variance_eq_integral hF.aemeasurable]
  exact h

/-- Pass the exact smooth-case bound to a Gibbs limit. A common unnormalized
integrable majorant controls the partition, scalar square, and gradient square
and lets variance converge without overrestricting the tests. -/
theorem gibbs_poincare_of_smoothApprox [CompleteSpace E]
    {W B f : E → ℝ} {u : ℕ → E → ℝ} {m : ℝ} {M : ℕ → ℝ}
    (hW : Continuous W) (hf : ContDiff ℝ 1 f)
    (hB : Integrable (fun x => Real.exp (-B x)) (volume : Measure E))
    (hBw : ∀ x, B x ≤ W x) (hBu : ∀ n x, B x ≤ u n x)
    (hu : ∀ n, ContDiff ℝ 2 (u n)) (hm : 0 < m) (hM : ∀ n, m ≤ M n)
    (hH : ∀ n, HessianBounds (u n) m (M n))
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (W x)))
    (hF : MemLp f 2 (gibbs B)) (hDF : MemLp (gradient f) 2 (gibbs B)) :
    m * variance f (gibbs W) ≤ ∫ x, ‖gradient f x‖^2 ∂(gibbs W) := by
  have hUB (Z : E → ℝ) (hZ : Continuous Z) (hBZ : ∀ x, B x ≤ Z x) :
      Integrable (fun x => Real.exp (-Z x)) (volume : Measure E) := by
    simpa using weighted_integrable_le (f:=fun _ => 1) hZ continuous_const hBZ (by simpa using hB)
  let : IsProbabilityMeasure (gibbs B) := gibbs_probability hB
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability (hUB W hW hBw)
  let : ∀ n, IsProbabilityMeasure (gibbs (u n)) := fun n => gibbs_probability (hUB _ (hu n).continuous (hBu n))
  let hCZ := partition_pos hW (hUB W hW hBw)
  have hFc := hf.continuous
  have hGc := continuous_gradient_c1 hf
  have hFu (n : ℕ) := memLp2_gibbs_of_le (hu n).continuous hFc (hBu n) hB hF
  have hGu (n : ℕ) := memLp2_gibbs_of_le (hu n).continuous hGc (hBu n) hB hDF
  have hFw := memLp2_gibbs_of_le hW hFc hBw hB hF
  have hmean := integral_gibbs_tendsto hFc (fun n => (hu n).continuous) hBu ht hB
    (hF.integrable (by norm_num)) hCZ
  have hsq := integral_gibbs_tendsto (hFc.pow 2) (fun n => (hu n).continuous) hBu ht hB
    hF.integrable_sq hCZ
  have hgrad := integral_gibbs_tendsto (hGc.norm.pow 2) (fun n => (hu n).continuous) hBu ht hB
    ((memLp_two_iff_integrable_sq_norm hDF.aestronglyMeasurable).mp hDF) hCZ
  have hVar : Tendsto (fun n => variance f (gibbs (u n))) atTop (𝓝 (variance f (gibbs W))) := by
    simp_rw [variance_eq_sub (hFu _), variance_eq_sub hFw]
    exact hsq.sub (hmean.pow 2)
  exact le_of_tendsto_of_tendsto (hVar.const_mul m) hgrad
    (Filter.Eventually.of_forall fun n =>
      gibbs_poincare_smooth (hu n) (hUB _ (hu n).continuous (hBu n)) hm (hM n) (hH n) hf (hFu n) (hGu n))

/-- Exact sharp Poincare constant for an actual C¹ Gibbs prior with the
original v13 Lipschitz gradient and strong-convexity assumptions.
The mode need not be at zero, and no C² assumption or bounded test is used. -/
theorem gibbs_poincare_of_strongConvex_lipschitz [CompleteSpace E] {W f : E → ℝ} {m M : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hW : Differentiable ℝ W)
    (hconv : StrongConvexOn (univ : Set E) m W)
    (hLip : ∀ x y, ‖fderiv ℝ W x - fderiv ℝ W y‖ ≤ M * ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, W x₀ ≤ W x)
    (hf : ContDiff ℝ 1 f) (hF : MemLp f 2 (gibbs W))
    (hDF : MemLp (gradient f) 2 (gibbs W)) :
    variance f (gibbs W) ≤ m⁻¹ * ∫ x, ‖gradient f x‖^2 ∂(gibbs W) := by
  have hb := bounds_of_strongConvex_lipschitz hconv hW hLip
  obtain ⟨u, hu, hU, hmajor, ht⟩ := hb.approx (volume : Measure E) hW.continuous hm.le (hm.le.trans hmM)
  have hInt := gibbs_integrable_of_mode hm hconv hW.continuous x₀ hmode
  have h := gibbs_poincare_of_smoothApprox (B:=W) (M:=fun _ => M) hW.continuous hf hInt
    (fun _ => le_rfl) hmajor hu hm (fun _ => hmM) hU ht hF hDF
  rwa [← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]

end

end ColdStartV13.GibbsPoincare
