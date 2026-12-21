import ColdStartV13.SourcePlaneIntegrability

/-! All integrability hypotheses of the shifted plane follow from the
source density envelope and an L² slope on the input position. The
conditional comparison uses the same variance and score constants. -/
namespace ColdStartV13.SourcePlaneMomentUse
open MeasureTheory ProbabilityTheory InformationTheory Set Filter InnerProductSpace
open ColdStartV13.SourcePlaneIntegrability ColdStartV13.SourceShiftedPlane
open ColdStartV13.SourceGaussianTails ColdStartV13.PosteriorEntropyEnvelope
open ColdStartV13.PosteriorFisherEnvelope ColdStartV13.ShiftedPlaneAlgebra
open ColdStartV13.ShiftedPlane ColdStartV13.ScoreAlgebra ColdStartV13.EntropyJacobian
open ColdStartV13.GibbsCurvature ColdStartV13.HeatPosteriorUpper
open private ColdStartV13.KineticRefreshCurrent.inner_integrable from ColdStartV13.KineticRefreshCurrent
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem reference_memLp_and_integrable {U V : E → ℝ} (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume) (hTail : DensityTail (normalizedDensity U))
    (hV : ContDiff ℝ 1 V) {L : NNReal} (hLip : LipschitzWith L (fderiv ℝ V)) :
    MemLp (gradient V) 2 (gibbs U) ∧ Integrable V (gibbs U) := by
  obtain ⟨C,c,D,k,hC,hc,hD,hTop,hRat⟩ := hTail
  have hV' := gradient_continuous_of_C1 hV
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hV'.aestronglyMeasurable).2
    refine gibbs_integrable_polynomial hU hIU hc hTop (hV'.norm.pow 2)
      (sq_nonneg (‖fderiv ℝ V 0‖+(L:ℝ))) (k:=2) (fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (reference_gradient_envelope hV hLip x) 2).trans_eq
      (by rw [mul_pow])
  · apply gibbs_integrable_polynomial hU hIU hc hTop hV.continuous
      (by positivity) (reference_potential_envelope hV hLip)

theorem logRatio_integrable {U V : E→ℝ} (hU : ContDiff ℝ 1 U)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume) (hTail : DensityTail (normalizedDensity U))
    (hV : ContDiff ℝ 1 V) {L : NNReal} (hLip : LipschitzWith L (fderiv ℝ V)) :
    Integrable (gibbsLogRatio U V) (gibbs U) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  have hVI := (reference_memLp_and_integrable hU.continuous hIU hTail hV hLip).2
  obtain ⟨C,c,D,k,hC,hc,hD,hTop,hRat⟩ := hTail
  have hd : ContDiff ℝ 1 (normalizedDensity U) :=
    (Real.contDiff_exp.comp hU.neg).div_const _
  have hJ := gaussian_jet_of_polynomial_ratio hd (density_positive hU.continuous hIU)
    hC hc hD k hTop hRat
  have hUi := gibbs_potential_integrable_of_jet hU.continuous hIU hJ
  exact (hVI.sub hUi).add (integrable_const _)

omit [BorelSpace E] in
theorem conjugate_slope_integrable {V : E→ℝ} (hV : Continuous V) {m : ℝ}
    (hm : 0 < m) (hSC : StrongConvexOn (univ : Set E) m V)
    {μ : Measure E} [IsFiniteMeasure μ] {G : E→E} (hG : MemLp G 2 μ) :
    Integrable (fun x => conjugate V (G x)) μ := by
  obtain ⟨D,hD,hB⟩ := conjugate_quadratic_envelope hV hm hSC
  have hcont := conjugate_continuous_of_finite (finite_conjugate_of_strong_convex hm hV hSC)
  have hm' := hcont.comp_aestronglyMeasurable hG.aestronglyMeasurable
  have hGI := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  refine ((integrable_const (1:ℝ)).add hGI |>.const_mul D).mono' hm' ?_
  exact Eventually.of_forall fun x => hB (G x)

theorem forceGap_integrable {U V : E→ℝ} (hU : ContDiff ℝ 1 U)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume) (hTail : DensityTail (normalizedDensity U))
    (hV : ContDiff ℝ 1 V) {m : ℝ} {L : NNReal} (hm : 0 < m)
    (hSC : StrongConvexOn (univ : Set E) m V) (hLip : LipschitzWith L (fderiv ℝ V))
    {G : E→E} (hG : MemLp G 2 (gibbs U)) (ξ : ℝ) :
    Integrable (fun x => forceGap V x (gradient V x) (G x) ξ) (gibbs U) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  obtain ⟨hV2,hVI⟩ := reference_memLp_and_integrable hU.continuous hIU hTail hV hLip
  have hX := gibbs_position_memLp hU.continuous hIU hTail
  have hB := conjugate_slope_integrable hV.continuous hm hSC hG
  have hi : Integrable (fun x => inner ℝ (G x) x) (gibbs U) :=
    ColdStartV13.KineticRefreshCurrent.inner_integrable _ hG hX
  have hd := hG.sub hV2
  have hD := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1 hd
  exact (((hVI.add hB).sub hi).add (hD.div_const _))

theorem grad_logRatio_eq {U V : E→ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (x : E) :
    gradient (gibbsLogRatio U V) x = gradient V x-gradient U x := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient,map_sub,toDual_gradient,toDual_gradient]
  exact (((hV.differentiable_one x).hasFDerivAt.sub
    (hU.differentiable_one x).hasFDerivAt).add_const _).fderiv

theorem actual_fisher_finite {U V : E→ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hTail : DensityTail (normalizedDensity U)) {L : NNReal}
    (hLip : LipschitzWith L (fderiv ℝ V)) :
    let μ := gibbs U
    MemLp (fun x => gradient V x-gradient U x) 2 μ ∧
      gibbsFisher U V μ ≠ ⊤ ∧
      (gibbsFisher U V μ).toReal = ∫ x, ‖gradient V x-gradient U x‖^2 ∂μ := by
  intro μ
  have hd : MemLp (fun x => gradient V x-gradient U x) 2 μ :=
    (reference_memLp_and_integrable hU.continuous hIU hTail hV hLip).1.sub
      (gibbs_prior_score_memLp hU hIU hTail)
  have hD := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1 hd
  have hE (x : E) : ‖fderiv ℝ (gibbsLogRatio U V) x‖^2 =
      ‖gradient V x-gradient U x‖^2 := by
    rw [← gradient_norm_eq_fderiv_norm,grad_logRatio_eq hU hV]
  refine ⟨hd,?_,?_⟩
  · unfold gibbsFisher
    simp_rw [hE]
    rw [← ofReal_integral_eq_lintegral_ofReal hD (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  · rw [gibbsFisher_toReal U V hU hV]
    simp_rw [hE]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem posterior_integrable_of_prior (μ : Measure E) [IsProbabilityMeasure μ]
    {v : ℝ} (hv : 0 < v) (z : E) {f : E→ℝ} (hf : Integrable f μ) :
    Integrable f (ColdStartV13.HeatEquation.posterior μ v z) := by
  have hcont : Continuous (fun x : E => Real.exp (-‖x-z‖^2/(2*v))) := by fun_prop
  have hb (x : E) : Real.exp (-‖x-z‖^2/(2*v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hI : Integrable (fun x : E => Real.exp (-‖x-z‖^2/(2*v))) μ :=
    (integrable_const (1:ℝ)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hb x)
  unfold ColdStartV13.HeatEquation.posterior
  exact (integrable_tilted_iff hI f).mpr (hf.norm.mono'
    (hcont.aestronglyMeasurable.smul hf.aestronglyMeasurable) (Eventually.of_forall fun x => by
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb x)))

theorem conclusion_integrable_of_slope {U V : E→ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hTail : DensityTail (normalizedDensity U)) {m : ℝ} {L : NNReal}
    (hm : 0 < m) (hSC : StrongConvexOn (univ : Set E) m V)
    (hLip : LipschitzWith L (fderiv ℝ V)) {G : E→E} (hG : MemLp G 2 (gibbs U))
    (ξ v : ℝ) (w : E) :
    Integrable (fun x => conclusionIntegrand U V ξ v x (G x) w) (gibbs U) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  have hLL := logRatio_integrable hU hIU hTail hV hLip
  have hGap := forceGap_integrable hU hIU hTail hV hm hSC hLip hG ξ
  have hW := (hG.inner_const (𝕜:=ℝ) w).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hF := (actual_fisher_finite hU hV hIU hTail hLip).1
  have hFI := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  exact ((hLL.add hW).sub hGap).sub (hFI.const_mul v)

end
end ColdStartV13.SourcePlaneMomentUse
