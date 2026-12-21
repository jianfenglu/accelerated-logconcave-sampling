import ColdStartV13.CompactGibbsLogSobolev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Compact C¹ density tests for the Gibbs log-Sobolev inequality

Positive normalized compactly supported Haar mollifiers give smooth
density tests with pointwise convergence of the function and its derivative.
No additional moment or entropy assumption is imposed on the compact test.
-/

namespace ColdStartV13.BumpGibbsLogSobolev

open MeasureTheory Filter Set ContinuousLinearMap
open ColdStartV13.GibbsCurvature ColdStartV13.WeightedGibbsEntropy ColdStartV13.CompactGibbsLogSobolev
open scoped Convolution NNReal ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def shrinkingBump (n : ℕ) : ContDiffBump (0 : E) :=
  { rIn := ((n:ℝ)+1)⁻¹ / 2
    rOut := ((n:ℝ)+1)⁻¹
    rIn_pos := by positivity
    rIn_lt_rOut := by
      have : 0 < ((n:ℝ)+1)⁻¹ := by positivity
      linarith }

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inv_one_add_tendsto_zero :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private theorem normalized_convolution_norm_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (b : ContDiffBump (0:E))
    {g : E → F} {K : ℝ} (hK : ∀ x, ‖g x‖ ≤ K) (x : E) :
    ‖(b.normed volume ⋆[lsmul ℝ ℝ,volume] g) x‖ ≤ K := by
  rw [convolution_lsmul]
  apply (norm_integral_le_integral_norm _).trans
  have hi := b.integrable_normed (μ:= (volume : Measure E))
  have h := integral_mono_of_nonneg
    (μ:=(volume : Measure E))
    (f:=fun z => ‖b.normed volume z • g (x-z)‖)
    (g:=fun z => b.normed volume z*K)
    (Eventually.of_forall fun z => norm_nonneg _)
    (hi.mul_const K)
    (Eventually.of_forall fun z => by
      change ‖b.normed volume z • g (x-z)‖ ≤ b.normed volume z*K
      rw [norm_smul,Real.norm_of_nonneg (b.nonneg_normed (μ:=(volume : Measure E)) z)]
      exact mul_le_mul_of_nonneg_left (hK _) (b.nonneg_normed (μ:=(volume : Measure E)) z))
  rwa [integral_mul_const,b.integral_normed,one_mul] at h

private theorem sq_norm_bound {a K : ℝ} (ha : ‖a‖ ≤ K) : a^2 ≤ K^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg a) ha 2
  rwa [Real.norm_eq_abs,sq_abs] at h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Entropy passes to the pointwise limit for uniformly bounded functions. -/
theorem compact_weightEntropy_limit (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} {fn : ℕ → E → ℝ} {M : ℝ}
    (hfn : ∀ n, Continuous (fn n)) (hM : ∀ n x, ‖fn n x‖ ≤ M)
    (ht : ∀ x, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => weightEntropy μ (fun x => fn n x ^ 2)) atTop
      (𝓝 (weightEntropy μ (fun x => f x^2))) := by
  let ψ := fun a : ℝ => a*Real.log a
  have hc : Continuous ψ := Real.continuous_mul_log
  have hK : IsCompact ((fun a => ‖ψ a‖) '' Icc (0:ℝ) (M^2)) := isCompact_Icc.image hc.norm
  obtain ⟨K,hK⟩ := hK.bddAbove
  have hw (n : ℕ) (x : E) : fn n x^2 ∈ Icc (0:ℝ) (M^2) :=
    ⟨sq_nonneg _,sq_norm_bound (hM n x)⟩
  have htsq (x : E) : Tendsto (fun n => fn n x^2) atTop (𝓝 (f x^2)) := (ht x).pow 2
  have hm := tendsto_integral_of_dominated_convergence
    (μ:=μ) (F:=fun n x => fn n x^2) (f:=fun x => f x^2) (fun _ => M^2)
    (fun n => ((hfn n).pow 2).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hw n x).1]
      exact (hw n x).2)
    (Eventually.of_forall htsq)
  have hp := tendsto_integral_of_dominated_convergence
    (μ:=μ) (F:=fun n x => ψ (fn n x^2)) (f:=fun x => ψ (f x^2)) (fun _ => K)
    (fun n => (hc.comp ((hfn n).pow 2)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => hK ⟨_,hw n x,rfl⟩)
    (Eventually.of_forall fun x => hc.continuousAt.tendsto.comp (htsq x))
  exact hp.sub (hc.continuousAt.tendsto.comp hm)

/-- Compact C¹ tests obtained from the C² theorem by actual normalized
Lebesgue convolution, with no black-box dense-class input. -/
theorem compact_gibbs_logSobolev_C1 {V f : E → ℝ} [Nontrivial E]
    {m : ℝ} {B : ℝ≥0} (hm : 0 < m) (hmB : m ≤ (B:ℝ))
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hV : Differentiable ℝ V) (hBV : LipschitzWith B (fderiv ℝ V))
    (hsc : StrongConvexOn Set.univ m V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hV4 : MemLp (id : E → E) 4 (gibbs V)) :
    weightEntropy (gibbs V) (fun x => f x^2) ≤
      (2/m)*(∫ x, ‖fderiv ℝ f x‖^2 ∂(gibbs V)) := by
  let μ := gibbs V
  let : IsProbabilityMeasure μ := gibbs_probability hIV
  let b := shrinkingBump (E:=E)
  let k := fun n => (b n).normed (volume : Measure E)
  let fn := fun n => k n ⋆[lsmul ℝ ℝ,volume] f
  have hk (n : ℕ) : HasCompactSupport (k n) := (b n).hasCompactSupport_normed
  have hsmooth (n : ℕ) : ContDiff ℝ 2 (fn n) :=
    (hk n).contDiff_convolution_left _ (b n).contDiff_normed hf.continuous.locallyIntegrable
  have hsupp (n : ℕ) : HasCompactSupport (fn n) := (hk n).convolution (lsmul ℝ ℝ) hs
  have hr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := inv_one_add_tendsto_zero
  have hdf := hf.continuous_fderiv one_ne_zero
  have hd (n : ℕ) (x : E) :
      fderiv ℝ (fn n) x = (k n ⋆[lsmul ℝ ℝ,volume] fderiv ℝ f) x := by
    have hd := (hs.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
      ((b n).integrable_normed (μ:=(volume : Measure E))).locallyIntegrable hf x).fderiv
    rwa [show (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR E =
      (lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) by
        ext a D
        rfl] at hd
  have hv (x : E) : Tendsto (fun n => fn n x) atTop (𝓝 (f x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (μ:=(volume : Measure E)) hr hf.continuous x
  have hdt (x : E) : Tendsto (fun n => fderiv ℝ (fn n) x) atTop (𝓝 (fderiv ℝ f x)) := by
    simp_rw [hd]
    exact ContDiffBump.convolution_tendsto_right_of_continuous
      (μ:=(volume : Measure E)) hr hdf x
  obtain ⟨M,hM⟩ := hf.continuous.bounded_above_of_compact_support hs
  obtain ⟨D,hD⟩ := hdf.bounded_above_of_compact_support (hs.fderiv ℝ)
  have hent := compact_weightEntropy_limit μ (fun n => (hsmooth n).continuous)
    (fun n x => normalized_convolution_norm_le (b n) hM x) hv
  have he := tendsto_integral_of_dominated_convergence
    (μ:=μ) (F:=fun n x => ‖fderiv ℝ (fn n) x‖^2) (f:=fun x => ‖fderiv ℝ f x‖^2) (fun _ => D^2)
    (fun n => (((hsmooth n).continuous_fderiv (by norm_num)).norm.pow 2).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _),hd n x]
      exact pow_le_pow_left₀ (norm_nonneg _) (normalized_convolution_norm_le (b n) hD x) 2)
    (Eventually.of_forall fun x => ((hdt x).norm).pow 2)
  exact le_of_tendsto_of_tendsto hent (tendsto_const_nhds.mul he)
    (Eventually.of_forall fun n =>
      compact_gibbs_logSobolev_C2 hm hmB (hsmooth n) (hsupp n) hV hBV hsc hIV hV4)

end
end ColdStartV13.BumpGibbsLogSobolev
