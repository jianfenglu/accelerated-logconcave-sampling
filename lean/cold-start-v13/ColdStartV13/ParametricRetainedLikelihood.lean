import ColdStartV13.RetainedWarmLikelihood
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Joint Borel retained likelihood for actual history-varying priors
and retained precisions. -/
namespace ColdStartV13.ParametricRetainedLikelihood
open MeasureTheory ProbabilityTheory
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.HeatEquation
noncomputable section
variable {H E : Type*} [MeasurableSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem parametric_ell_measurable (P : Kernel H E) [IsMarkovKernel P]
    {β : H→ℝ} (hβ : Measurable β) :
    Measurable (fun p : H×E => ell (P p.1) (β p.1) p.2) := by
  let F := fun p : (H×E)×E => weight (1-(β p.1.1)^2) p.1.2 ((β p.1.1) • p.2)
  let K : Kernel (H×E) E := P.comap (Prod.fst : H×E→H) measurable_fst
  have hF : Measurable F := by unfold F weight; fun_prop
  have hI := (hF.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable
  have he : (fun p : H×E => normalizer (scaledPrior (P p.1) (β p.1)) (1-(β p.1)^2) p.2) =
      fun p : H×E => ∫ a, F (p,a) ∂K p := by
    funext p
    unfold normalizer scaledPrior K
    rw [Kernel.comap_apply]
    exact integral_map (by fun_prop) (by unfold weight; fun_prop)
  have hNorm := he.symm ▸ hI
  unfold ell density prefactor
  fun_prop

end
end ColdStartV13.ParametricRetainedLikelihood
