import ColdStartV13.ModerateInitializationBudget

/-! Match the source kinetic Gaussian seed to the already-proved exact
schedule initialization entropy and Fisher estimates. -/
namespace ColdStartV13.KineticSeedScoreIdentity
open Set MeasureTheory InformationTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.HeatEquation
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail ColdStartV13.HeatPosteriorUpper
open ColdStartV13.ExactLMCMixing ColdStartV13.Precision
open ColdStartV13.ModerateInitializationEntropy ColdStartV13.ModerateInitializationMoments
open ColdStartV13.ModerateInitializationBudget
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem seed_fderiv_quadratic (x : E) :
    fderiv ℝ (quadratic 1) x = innerSL ℝ x := by
  unfold quadratic
  rw [fderiv_const_mul (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt,fderiv_norm_sq_apply]
  rw [two_nsmul,smul_add,← add_smul]
  norm_num

theorem gibbsFisher_seed_score
    (W : E→ℝ) (hIW : Integrable (fun x => Real.exp (-W x)) volume) :
    (gibbsFisher (quadratic 1) (J W) (stdGaussian (E))).toReal =
      ∫ z : E×E, ‖positionRelativeScore W z.1‖^2 ∂law (E) := by
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hP := gaussian_density_contDiff_pos (gibbs W) (v:=1) one_pos
  have hJ : ContDiff ℝ 1 (J W) :=
    ((hP.1.log (fun x => (hP.2 x).ne')).neg).of_le (by norm_num)
  have hQ : ContDiff ℝ 1 (quadratic (E:=E) 1) := by
    change ContDiff ℝ 1 ((1/2:ℝ) • (fun x : E => ‖x‖^2))
    exact ContDiff.const_smul (1/2:ℝ) (contDiff_norm_sq ℝ (E:=E))
  have hEq (x : E) :
      fderiv ℝ (gibbsLogRatio (quadratic 1) (J W)) x = positionRelativeScore W x := by
    unfold gibbsLogRatio positionRelativeScore
    rw [fderiv_add_const]
    change fderiv ℝ (J W-quadratic 1) x = _
    rw [fderiv_sub (hJ.differentiable_one x) (hQ.differentiable_one x),seed_fderiv_quadratic]
  unfold law
  rw [gibbsFisher_toReal _ _ hQ hJ]
  simp_rw [hEq]
  simpa only [probReal_univ,one_smul] using
    (integral_fun_fst (μ:=stdGaussian E) (ν:=stdGaussian E)
      (fun x : E => ‖positionRelativeScore W x‖^2)).symm

end
end ColdStartV13.KineticSeedScoreIdentity

#print axioms ColdStartV13.KineticSeedScoreIdentity.gibbsFisher_seed_score
