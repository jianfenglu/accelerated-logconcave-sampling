import ColdStartV13.GibbsLikelihoodLogSobolev
import ColdStartV13.GibbsLowerCurvatureTransport
import ColdStartV13.GibbsMode

/-!
# Sharp lower-curvature-only Gibbs log-Sobolev

Continuous strongly convex references are approximated by the previously
checked Moreau/mollifier construction. Its exact common Gaussian majorant
lets all three compact test integrals pass to the limit. The density cutoff
then works in the final measure and needs only finite square mass and energy.
-/

namespace ColdStartV13.GibbsLowerCurvatureLogSobolev

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.WeightedGibbsEntropy
open ColdStartV13.BumpGibbsLogSobolev ColdStartV13.GibbsDensityLogSobolev
open ColdStartV13.GibbsLikelihoodLogSobolev ColdStartV13.GibbsPoincare
open ColdStartV13.GibbsPoincareLowerOnly ColdStartV13.GibbsFourthMoment ColdStartV13.GibbsMode
open scoped NNReal ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- Both internal adapters are reused as their already checked proof terms.
open Lean Elab Term Meta in
local elab "checked_smooth_curvature%" proof:ident : term => do
  let mod := `ColdStartV13.SmoothGibbsCurvature
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ proof.getId))

open Lean Elab Term Meta in
local elab "checked_lower_transport%" proof:ident : term => do
  let mod := `ColdStartV13.GibbsLowerCurvatureTransport
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ proof.getId))

/-- Compact tests with a continuous strongly convex reference, without any
Lipschitz or differentiability hypothesis on the reference potential. -/
theorem compact_gibbs_logSobolev_lowerOnly {W f : E → ℝ} [Nontrivial E]
    {m : ℝ} (hm : 0 < m) (hW : Continuous W) (hsc : StrongConvexOn univ m W)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    weightEntropy (gibbs W) (fun x => f x^2) ≤
      (2/m)*(∫ x, ‖fderiv ℝ f x‖^2 ∂(gibbs W)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨y,hy⟩ := exists_strongConvexMode hm hW hsc
  let B := modeQuadratic m (W y) y
  have hWI := gibbs_integrable_of_mode hm hsc hW y hy
  have hBI : Integrable (fun x => Real.exp (-B x)) (volume : Measure E) := by
    have hB : ContDiff ℝ 2 B :=
      contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ)))
    apply ColdStartV13.SmoothGibbsCurvature.integral_finite_of_hessian_lower hB hm
    intro x v
    have hB₁ (z : E) : fderiv ℝ B z = m • innerSL ℝ (z-y) := by
      have h : HasFDerivAt B (m • innerSL ℝ (z-y)) z := by
        convert ((((hasFDerivAt_id z).sub_const y).norm_sq).const_mul (m/2)).const_add (W y) using 1
        · rfl
        · ext a
          simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,
            ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,id_eq]
          ring
      exact h.fderiv
    change m*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ B) x v v
    rw [funext hB₁]
    let J : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ
    have hJ : HasFDerivAt (fun z => J (z-y)) J x := by
      simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
        J.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    change m*‖v‖^2 ≤ fderiv ℝ (m • (fun z => J (z-y))) x v v
    rw [(hJ.const_smul m).fderiv]
    change m*‖v‖^2 ≤ m*inner ℝ v v
    rw [real_inner_self_eq_norm_sq]
  let : IsProbabilityMeasure (gibbs B) := gibbs_probability hBI
  obtain ⟨u,L,hu,hH,hL,hBu,ht⟩ := smoothApprox_modeQuadratic hm hW hsc y hy
  have hI (n : ℕ) : Integrable (fun x => Real.exp (-u n x)) (volume : Measure E) :=
    hBI.mono' ((hu n).continuous.neg.rexp).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (neg_le_neg (hBu n x)))
  have hls (n : ℕ) : weightEntropy (gibbs (u n)) (fun x => f x^2) ≤
      (2/m)*(∫ x, ‖fderiv ℝ f x‖^2 ∂(gibbs (u n))) := by
    have hLn := hm.le.trans (hL n)
    exact compact_gibbs_logSobolev_C1 (B:=⟨L n,hLn⟩) hm (hL n) hf hs
      ((hu n).differentiable (by norm_num))
      ((checked_smooth_curvature% fderiv_lipschitz) (hu n) hm.le hLn (hH n))
      ((checked_lower_transport% strongConvex_of_hessian) (hu n) (hH n)) (hI n)
      (gibbs_fourth_moment_of_quadratic_lower (by positivity : 0 < m/2)
        (hu n).continuous (hI n) y (hBu n))
  let ψ := fun a : ℝ => a * Real.log a
  have hψ : Continuous ψ := Real.continuous_mul_log
  have hfs : HasCompactSupport (fun x => f x^2) := hs.mono (fun x hx => by
    contrapose! hx
    simp [Function.mem_support] at hx
    simp [Function.mem_support,hx])
  have hps : HasCompactSupport (fun x => ψ (f x^2)) := hfs.mono (fun x hx => by
    contrapose! hx
    simp [Function.mem_support] at hx
    simp [Function.mem_support,ψ,hx])
  have hDs : HasCompactSupport (fun x => ‖fderiv ℝ f x‖^2) :=
    (hs.fderiv ℝ).mono (fun x hx => by
      contrapose! hx
      simp [Function.mem_support] at hx
      simp [Function.mem_support,hx])
  have htI {g : E → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) :
      Tendsto (fun n => ∫ x, g x ∂(gibbs (u n))) atTop (𝓝 (∫ x, g x ∂(gibbs W))) :=
    integral_gibbs_tendsto hg (fun n => (hu n).continuous) hBu ht hBI
      (hg.integrable_of_hasCompactSupport hgs) (partition_pos hW hWI)
  have hmL := htI (hf.continuous.pow 2) hfs
  have hhL := htI (hψ.comp (hf.continuous.pow 2)) hps
  have heL := htI ((hf.continuous_fderiv one_ne_zero).norm.pow 2) hDs
  exact le_of_tendsto_of_tendsto (hhL.sub (hψ.continuousAt.tendsto.comp hmL))
    (tendsto_const_nhds.mul heL) (Eventually.of_forall hls)

/-- Exact function-form LSI for every finite-energy C¹ density test
and continuous strongly convex reference. The reference mode, partition,
and approximant fourth moments are constructed, not premises. -/
theorem gibbs_density_logSobolev_lowerOnly {W f : E → ℝ} [Nontrivial E]
    {m : ℝ} (hm : 0 < m) (hW : Continuous W) (hsc : StrongConvexOn univ m W)
    (hf : ContDiff ℝ 1 f) (hf2 : MemLp f 2 (gibbs W))
    (hdf2 : MemLp (fderiv ℝ f) 2 (gibbs W)) :
    Integrable (fun x => f x^2 * Real.log (f x^2)) (gibbs W) ∧
      weightEntropy (gibbs W) (fun x => f x^2) ≤
        (2/m)*(∫ x, ‖fderiv ℝ f x‖^2 ∂(gibbs W)) := by
  obtain ⟨y,hy⟩ := exists_strongConvexMode hm hW hsc
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability (gibbs_integrable_of_mode hm hsc hW y hy)
  exact density_logSobolev_of_compact (fun _ => compact_gibbs_logSobolev_lowerOnly hm hW hsc)
    hf hf2 hdf2

/-- Exact KL–Fisher LSI on all positive C¹ likelihood ratios relative to a
continuous strongly convex reference. No upper curvature, reference
derivative regularity, moment, or finite Fisher premise is imposed. -/
theorem gibbs_kl_tilted_lowerOnly {W ell : E → ℝ} [Nontrivial E]
    {m : ℝ} (hm : 0 < m) (hW : Continuous W) (hsc : StrongConvexOn univ m W)
    (hEll : ContDiff ℝ 1 ell)
    (hIT : Integrable (fun x => Real.exp (ell x)) (gibbs W)) :
    klDiv ((gibbs W).tilted ell) (gibbs W) ≤
      ENNReal.ofReal (1/(2*m))*likelihoodFisher (gibbs W) ell := by
  obtain ⟨y,hy⟩ := exists_strongConvexMode hm hW hsc
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability (gibbs_integrable_of_mode hm hsc hW y hy)
  exact kl_tilted_le_of_densityLogSobolev (gibbs W) hm
    (fun _ hf hf2 hdf2 => gibbs_density_logSobolev_lowerOnly hm hW hsc hf hf2 hdf2)
    hEll hIT

end
end ColdStartV13.GibbsLowerCurvatureLogSobolev
