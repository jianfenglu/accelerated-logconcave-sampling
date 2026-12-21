import ColdStartV13.EulerEntropyDissipation

/-!
# Dissipative rate along the actual positive-time Euler interpolation

This combines the exact conditional Gaussian work identity, drift approximation
error, score-moment integration by parts, and continuous Gibbs LSI.
It does not use continuity of entropy at time zero.
-/

namespace ColdStartV13.EulerEntropyRate

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Metric InformationTheory
open ColdStartV13.EulerMixtureFisher ColdStartV13.EulerEntropyDissipation
open ColdStartV13.ExactLMCMixing ColdStartV13.ApproxLMCTransfer ColdStartV13.GibbsCurvature
open scoped RealInnerProductSpace ENNReal NNReal ProbabilityTheory Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [Nontrivial E]

/-- The exact positive-time KL rate of Chewi's LMC proof, applied to the
genuine frozen Euler step. These are all source Moreau hypotheses. -/
theorem euler_entropy_rate {W : E → ℝ} (hW : ContDiff ℝ 1 W) {m : ℝ} (hm : 0 < m)
    (hSC : StrongConvexOn univ m W) (hW0 : ∀ y, 0 ≤ W y)
    (hWq : ∀ y, W y ≤ ‖y‖^2/2)
    (hG1 : ∀ y, ‖gradient W y‖ ≤ ‖y‖) (hG : LipschitzWith 1 (gradient W))
    (μ : Measure E) [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) (hM : Integrable (fun x => Real.exp (θ*‖x‖^2)) μ)
    {t h : ℝ} (ht : 0 < t) (hth : t ≤ h) (hh : h ≤ 1/4)
    (hX : MemLp (fun x : E => x) 2 μ) :
    let g := gradient W
    let K := fun u => (klDiv (interpolationLaw g u μ) (gibbs W)).toReal
    ∃ k', HasDerivAt K k' t ∧ k' ≤ -m * K t + 6 * (Module.finrank ℝ E : ℝ) * h := by
  intro g K
  let T := fun z : E×E => z.1-t • g z.1+Real.sqrt (2*t) • z.2
  let μZ := μ.prod (stdGaussian E)
  let P := interpolationLaw g t μ
  let ell := relativeLogLikelihood g μ t W
  let I := ∫ y, ‖fderiv ℝ ell y‖^2 ∂P
  let R := fun z : E×E => g (T z)-g z.1
  let J := ∫ z, fderiv ℝ ell (T z) (R z) ∂μZ
  have hg := hG.continuous.measurable
  have hWZ : W 0 = 0 := le_antisymm (by simpa using hWq (0:E)) (hW0 0)
  have hWI := gibbs_integrable_of_mode hm hSC hW.continuous 0 (fun y => hWZ.symm ▸ hW0 y)
  have hK := lmcStep_markov g hg t
  have hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (lmcStep g t ∘ₘ μ))
  have hT : Measurable T := by unfold T; fun_prop
  have hTeq : P = μZ.map T := interpolationLaw_eq_map g hg t
  have hG2 : MemLp g 2 μ :=
    hX.norm.mono' hg.aestronglyMeasurable (Eventually.of_forall hG1)
  have hGZ : MemLp (fun z : E×E => g z.1) 2 μZ := hG2.comp_fst _
  have hT2 : MemLp T 2 μZ := by
    unfold T
    exact ((hX.comp_fst _).sub (hGZ.const_smul t)).add
      ((IsGaussian.memLp_two_fun_id (μ:=stdGaussian E)).comp_snd μ |>.const_smul (Real.sqrt (2*t)))
  have hY2 : MemLp (fun y : E => y) 2 P := by
    rw [hTeq]
    exact (memLp_map_measure_iff (by fun_prop) hT.aemeasurable).2 hT2
  have hGm : MemLp g 2 P := hY2.norm.mono' hg.aestronglyMeasurable (Eventually.of_forall hG1)
  have hGT : MemLp (fun z => g (T z)) 2 μZ := by
    rw [hTeq] at hGm
    exact (memLp_map_measure_iff hg.aestronglyMeasurable hT.aemeasurable).1 hGm
  have hR : MemLp R 2 μZ := hGT.sub hGZ
  have hn (y : E) : ‖fderiv ℝ W y‖ = ‖g y‖ := by
    rw [← toDual_gradient, (toDual ℝ E).norm_map]
  have hWD : Integrable (fun y => ‖fderiv ℝ W y‖^2) P := by
    have h := (memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable).mp hGm
    simpa only [hn] using h
  have hRI := euler_relative_score_sq_integrable g hg μ ht hW hWD
  have hEll := (euler_eq_gibbs_tilt g hg μ ht hW hWI).1
  have hDC := hEll.continuous_fderiv (by norm_num)
  have hD2 : MemLp (fderiv ℝ ell) 2 P :=
    (memLp_two_iff_integrable_sq_norm hDC.aestronglyMeasurable).2 hRI
  have hDT : MemLp (fun z => fderiv ℝ ell (T z)) 2 μZ := by
    rw [hTeq] at hD2
    exact (memLp_map_measure_iff hDC.aestronglyMeasurable hT.aemeasurable).1 hD2
  have hDI := (memLp_two_iff_integrable_sq_norm hDT.aestronglyMeasurable).mp hDT
  have hR2 := (memLp_two_iff_integrable_sq_norm hR.aestronglyMeasurable).mp hR
  have hJ : Integrable (fun z => fderiv ℝ ell (T z) (R z)) μZ := by
    refine (hDT.norm.integrable_mul hR.norm).mono' ?_ ?_
    · exact (((isBoundedBilinearMap_apply (𝕜:=ℝ) (F:=ℝ)).continuous).comp_aestronglyMeasurable
        (hDT.aestronglyMeasurable.prodMk hR.aestronglyMeasurable))
    · exact Eventually.of_forall fun z => (fderiv ℝ ell (T z)).le_opNorm (R z)
  have hyoung (z : E×E) :
      fderiv ℝ ell (T z) (R z) ≤ ‖fderiv ℝ ell (T z)‖ ^ 2 / 4 + ‖R z‖ ^ 2 := by
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply ((fderiv ℝ ell (T z)).le_opNorm (R z)).trans
    nlinarith only [sq_nonneg (‖fderiv ℝ ell (T z)‖/2 - ‖R z‖)]
  have hJR : J ≤ I/4 + ∫ z, ‖R z‖^2 ∂μZ := by
    have h := integral_mono hJ ((hDI.div_const 4).add hR2) hyoung
    have he_add : (∫ z, ‖fderiv ℝ ell (T z)‖^2 / 4 + ‖R z‖^2 ∂μZ) =
        (∫ z, ‖fderiv ℝ ell (T z)‖^2 ∂μZ)/4+(∫ z, ‖R z‖^2 ∂μZ) := by
      calc
        _ = (∫ z, ‖fderiv ℝ ell (T z)‖^2/4 ∂μZ) + ∫ z, ‖R z‖^2 ∂μZ :=
          integral_add (hDI.div_const 4) hR2
        _ = _ := by rw [integral_div] 
    change J ≤ (∫ z, ‖fderiv ℝ ell (T z)‖^2 / 4 + ‖R z‖^2 ∂μZ) at h
    rw [he_add] at h
    have he : (∫ z, ‖fderiv ℝ ell (T z)‖^2 ∂μZ) = I := by
      unfold I
      rw [hTeq]
      exact (integral_map hT.aemeasurable (f:=fun y => ‖fderiv ℝ ell y‖^2)
        ((hDC.norm.pow 2).aestronglyMeasurable)).symm
    simpa only [he] using h
  have hDL : LipschitzWith 1 (fderiv ℝ W) := by
    have he : fderiv ℝ W = (toDual ℝ E) ∘ g := funext fun y => toDual_gradient.symm
    rw [he]
    simpa only [one_mul] using (toDual ℝ E).isometry.lipschitzWith.comp hG
  have hIg := euler_score_moment_bound g hg μ ht hW hDL hWD
  simp_rw [hn] at hIg
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hDR := interpolation_drift_error g hG ht.le hth hh hI0
    ((memLp_two_iff_integrable_sq_norm hG2.aestronglyMeasurable).mp hG2) hIg
  have hPair : interpolationJoint g t μ = μZ.map (fun z => (z.1,T z)) := rfl
  rw [hPair,integral_map (by fun_prop) (by fun_prop)] at hDR
  change (∫ z, ‖R z‖^2 ∂μZ) ≤ _ at hDR
  have hLI := euler_kl_le_fisher g hg μ ht hm hW hSC hWI hWD
  change K t ≤ I/(2*m) at hLI
  have hLI' := (le_div_iff₀ (show 0 < 2*m by positivity)).mp hLI
  refine ⟨-I+J,euler_entropy_dissipation hW hW0 hWq hWI hG1 μ hθ hM ht hX,?_⟩
  nlinarith only [hJR,hDR,hLI']

end
end ColdStartV13.EulerEntropyRate
