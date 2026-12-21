import ColdStartV13.VisitActualPhaseMomentumL2
import ColdStartV13.HeatEntropyDrop
import ColdStartV13.GaussianHilbertSchmidt
import Mathlib.Probability.Moments.CovarianceBilin

namespace ColdStartV13.VisitInitialGaussianRegression
open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open ColdStartV13.VisitActualPhaseMomentumL2 ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianConvolution
open ColdStartV13.PosteriorMoments ColdStartV13.HeatEntropyDrop
open scoped ENNReal ProbabilityTheory RealInnerProductSpace
open private gaussian_inner_sq from ColdStartV13.GaussianHilbertSchmidt
open private gain_data from ColdStartV13.VisitFullMomentumHeatScore
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "G" => stdGaussian X

private theorem inner_memLp {ν : Measure X} (h : MemLp (id : X→X) 2 ν) (u : X) :
    MemLp (fun a=>⟪u,a⟫_ℝ) 2 ν := by
  simpa only [id_eq] using h.const_inner u

/-- Pointwise Bayesian risk comparison against the observed vector
itself. no uniform covariance bound on a posterior is asserted. -/
theorem posterior_predictor_point (μ : Measure X) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0<r) (y v : X) :
    ENNReal.ofReal (covarianceBilin (posterior μ r y) v v) ≤
      ∫⁻ a,ENNReal.ofReal (⟪v,a-y⟫_ℝ^2) ∂posterior μ r y := by
  let ν := posterior μ r y
  obtain ⟨hν,hmem⟩ := position_memLp μ hr y
  let : IsProbabilityMeasure ν := hν
  let U := fun a : X=>⟪v,a⟫_ℝ
  let W := fun a : X=>⟪v,a-y⟫_ℝ
  have hU : MemLp U 2 ν := inner_memLp hmem v
  have he : W=fun a=>U a-⟪v,y⟫_ℝ := by funext a; exact inner_sub_right v a y
  have hW : MemLp W 2 ν := by rw [he]; exact hU.sub (memLp_const _)
  have hh := variance_sub_const hU.aestronglyMeasurable ⟪v,y⟫_ℝ
  rw [←he,variance_eq_sub hW] at hh
  change ENNReal.ofReal (covarianceBilin ν v v) ≤ ∫⁻ a,ENNReal.ofReal (W a^2) ∂ν
  rw [covarianceBilin_self hmem,←ofReal_integral_eq_lintegral_ofReal hW.integrable_sq
    (ae_of_all _ (fun a=>sq_nonneg (W a)))]
  apply ENNReal.ofReal_le_ofReal
  change variance U ν≤∫ a,W a^2 ∂ν
  rw [←hh]
  exact sub_le_self _ (sq_nonneg _)

/-- Actual Gaussian posterior risk in a direction at observation
P+rG. Integrates over the true measurement marginal and then uses
the very same generated Gaussian sample. -/
theorem posterior_predictor_direction (μ : Measure X) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0<r) (v : X) :
    (∫⁻ y,ENNReal.ofReal (covarianceBilin (posterior μ r y) v v) ∂observedLaw μ r) ≤
      ENNReal.ofReal (r^2*‖v‖^2) := by
  let J := fun z : X×X=>ENNReal.ofReal (⟪v,z.2-z.1⟫_ℝ^2)
  have hJ : Measurable J := by dsimp only [J]; fun_prop
  let : IsMarkovKernel (posteriorKernel μ r) := posteriorKernel_markov μ hr
  have hProb : IsProbabilityMeasure (observedLaw μ r) := by
    rw [observedLaw_eq_map]
    exact (Measure.isProbabilityMeasure_map_iff
      (show Measurable (fun z : X×X=>z.1+r • z.2) from by fun_prop).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (observedLaw μ r) := hProb
  have hM : observationJoint μ r=observedLaw μ r ⊗ₘ posteriorKernel μ r :=
    observationJoint_disintegrates_fst μ hr
  have hA :
      (∫⁻ y,∫⁻ a,ENNReal.ofReal (⟪v,a-y⟫_ℝ^2) ∂posterior μ r y ∂observedLaw μ r) =
      ∫⁻ z,J z ∂observationJoint μ r := by
    rw [hM,Measure.lintegral_compProd hJ]
    simp only [J,posteriorKernel_apply]
  refine (lintegral_mono (fun y=>posterior_predictor_point μ hr y v)).trans ?_
  rw [hA,observationJoint,lintegral_map hJ (by fun_prop)]
  have hEq (z : X×X) : J (z.1+r • z.2,z.1)=ENNReal.ofReal ((r*⟪v,z.2⟫_ℝ)^2) := by
    dsimp only [J]
    rw [show z.1-(z.1+r • z.2)=-(r • z.2) by abel,inner_neg_right,real_inner_smul_right,neg_sq]
  simp_rw [hEq]
  rw [lintegral_prod _ (by fun_prop)]
  change (∫⁻ _ : X,∫⁻ y : X,ENNReal.ofReal ((r*⟪v,y⟫_ℝ)^2) ∂G ∂μ) ≤ _
  rw [lintegral_const,measure_univ,mul_one]
  have hI := ((inner_memLp (ν:=G) IsGaussian.memLp_two_id v).const_mul r).integrable_sq
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun z=>sq_nonneg _))]
  simp_rw [mul_pow]
  rw [integral_const_mul,gaussian_inner_sq]


#print axioms posterior_predictor_point
#print axioms posterior_predictor_direction
end
end ColdStartV13.VisitInitialGaussianRegression
