import ColdStartV13.ComparisonPosteriorForce
import ColdStartV13.ObservationDerivatives

/-! The original comparison force family meets the local C¹ hypothesis
of the initial block. This uses positive Gaussian smoothing, without
assuming Hessian regularity of the unsmoothed objective. -/
namespace ColdStartV13.InitialActualForceSmooth
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ENNReal NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

theorem actual_posterior_force_contDiff {F : E→ℝ} (hF : ContDiff ℝ 1 F)
    {a : NNReal} (hL : LipschitzWith a (gradient F))
    (hZ : Integrable (fun x => Real.exp (-F x)) volume) {r : ℝ} (hr : 0<r) :
    ContDiff ℝ 1 (meanForce (gibbs F) F r) := by
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  rw [funext (meanForce_eq_gradient_smoothed hF hL hZ hr)]
  change ContDiff ℝ 1 ((toDual ℝ E).symm ∘ fderiv ℝ (smoothedPotential (gibbs F) r))
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    ((smoothedPotential_contDiff (gibbs F) hr).fderiv_right (m:=1) (by norm_num))

end
end ColdStartV13.InitialActualForceSmooth

