import ColdStartV13.ModerateInitializationMoments

/-!
# The actual initial phase log likelihood after momentum observation

The smooth representative used in the initial Fisher and zero-current
proofs agrees a.e. with the genuine relative log Radon–Nikodym derivative.
-/
namespace ColdStartV13.ModerateInitializationLikelihood

open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail
open ColdStartV13.ModerateInitializationEntropy ColdStartV13.ModerateInitializationMoments
open ColdStartV13.ExactLMCMixing ColdStartV13.HeatEquation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The source's relative phase score is represented by a smooth function
of position alone, with no density-ratio version chosen at a point. -/
theorem initial_actual_score_version {F : E → ℝ}
    (hI : Integrable (fun x => Real.exp (-F x)) (volume : Measure E)) :
    let μ := heatLaw (gibbs F) 1
    let φ := HeatPosteriorUpper.gibbsLogRatio (quadratic (E:=E) 1) (J F)
    llr (law E) (μ.prod (stdGaussian E)) =ᵐ[law E] (fun w => φ w.1) ∧
    (∀ x : E, fderiv ℝ φ x = positionRelativeScore F x) ∧
    (∀ x p : E, fderiv ℝ (fun _ : E => φ x) p = 0) := by
  intro μ φ
  let γ := stdGaussian E
  let Q := quadratic (E:=E) 1
  let R := Kernel.const E γ
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
  obtain ⟨hi,_,hEq⟩ := heat_potential_density hI
  have hm : μ = gibbs (J F) := hEq
  have hQ : γ = gibbs Q := gaussian_eq_gibbs_quadratic
  have hJexp : Integrable (fun x => Real.exp (-J F x)) (volume : Measure E) := by
    convert hi using 1
    funext x
    unfold J
    rw [neg_neg,Real.exp_log ((gaussian_density_contDiff_pos (gibbs F) one_pos).2 x)]
  let : IsProbabilityMeasure μ := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hAC : γ ≪ μ := by
    rw [hm,hQ]
    exact (tilted_absolutelyContinuous _ _).trans (absolutelyContinuous_tilted hJexp)
  have hAC' : (γ ⊗ₘ R) ≪ (μ ⊗ₘ R) := Measure.absolutelyContinuous_compProd_left_iff.mpr hAC
  have hRN := hAC' (rnDeriv_measure_compProd_left γ μ R)
  have h₁ : llr (γ ⊗ₘ R) (μ ⊗ₘ R) =ᵐ[γ ⊗ₘ R] (fun w => llr γ μ w.1) := by
    filter_upwards [hRN] with x hx
    exact congrArg (fun p : ℝ≥0∞ => Real.log p.toReal) hx
  have h₂ : llr γ μ =ᵐ[γ] φ := by
    rw [hQ,hm]
    exact HeatPosteriorUpper.gibbsLogRatio_ae Q (J F) (by unfold Q quadratic; fun_prop)
      (quadratic_integrable one_pos) hJexp
  have hJcont : ContDiff ℝ 2 (J F) := by
    obtain ⟨hc,hp⟩ := gaussian_density_contDiff_pos (gibbs F) (v:=1) one_pos
    exact (hc.log fun x => (hp x).ne').neg
  have hQcont : Continuous Q := by unfold Q quadratic; fun_prop
  have hφc : Continuous φ :=
    (hJcont.continuous.sub hQcont).add continuous_const
  have h₃ := Measure.ae_eq_compProd_of_ae_eq_fst R (measurable_llr γ μ) hφc.measurable h₂
  have hprod : γ ⊗ₘ R = law E := Measure.compProd_const
  have hprod' : μ ⊗ₘ R = μ.prod γ := Measure.compProd_const
  refine ⟨by simpa only [hprod,hprod'] using h₁.trans h₃,?_,?_⟩
  · intro x
    have hJd : DifferentiableAt ℝ (J F) x := hJcont.differentiable (by norm_num) x
    have hQd : HasFDerivAt Q (innerSL ℝ x) x := by
      have hh := (hasFDerivAt_id (𝕜:=ℝ) x).norm_sq.const_mul (1/2)
      change HasFDerivAt Q ((1/2:ℝ) • (2:ℕ) •
        (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ E)) x at hh
      rw [ContinuousLinearMap.comp_id, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hh
      norm_num at hh
      exact hh
    unfold φ HeatPosteriorUpper.gibbsLogRatio positionRelativeScore
    rw [fderiv_add_const]
    change fderiv ℝ (J F-Q) x = _
    rw [fderiv_sub hJd hQd.differentiableAt,hQd.fderiv]
  · intro x p
    change fderiv ℝ (Function.const E (φ x)) p = 0
    exact congr_fun (fderiv_const (𝕜:=ℝ) (E:=E) (φ x)) p

end
end ColdStartV13.ModerateInitializationLikelihood
