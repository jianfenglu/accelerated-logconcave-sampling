import ColdStartV13.ParametricRetainedLikelihood
import ColdStartV13.WarmArrayLikelihood

/-! Kernel consumer for the actual positive-noise retained momentum.
Joint measurability and the fibre tail/normalization hypotheses are
discharged for every history, not required from the caller. -/
namespace ColdStartV13.ActualWarmHistory
open MeasureTheory ProbabilityTheory
open ColdStartV13.ParametricRetainedLikelihood ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.WarmArrayLikelihood
open scoped ProbabilityTheory ENNReal
noncomputable section
variable {H E F : Type*} [MeasurableSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

def retainedKernel (P : Kernel H E) (β : H→ℝ) : Kernel H E :=
  (Kernel.const H (stdGaussian E)).withDensity
    (fun h y => ENNReal.ofReal (Real.exp (ell (P h) (β h) y)))

omit [CompleteSpace E] in
theorem retainedKernel_apply (P : Kernel H E) [IsMarkovKernel P] {β : H→ℝ} (hβ : Measurable β)
    (h : H) (hβ₀ : (β h)^2<1) :
    retainedKernel P β h = retainedLaw (P h) (β h) := by
  have hm := (parametric_ell_measurable P hβ).exp.ennreal_ofReal
  rw [retainedKernel,Kernel.withDensity_apply _ hm,Kernel.const_apply,
    retainedLaw_eq_tilted_reference_density _ hβ₀]

omit [CompleteSpace E] in
theorem retainedKernel_markov (P : Kernel H E) [IsMarkovKernel P] {β : H→ℝ}
    (hβ : Measurable β) (hβ₀ : ∀ h, (β h)^2<1) :
    IsMarkovKernel (retainedKernel P β) := by
  constructor
  intro h
  rw [retainedKernel_apply P hβ h (hβ₀ h)]
  unfold retainedLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem retained_array_true_likelihood (σ : Measure H) [SFinite σ]
    (P : Kernel H E) [IsMarkovKernel P] {β : H→ℝ} (hβ : Measurable β)
    (hβ₀ : ∀ h, (β h)^2<1) (J : E→L[ℝ]F)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ E) :
    ((σ ⊗ₘ retainedKernel P β).prod (stdGaussian F)).map
      (fun u : (H×E)×F => (u.1.1,ColdStartV13.VisitRankOneGaussian.replaceProjection J u.1.2 u.2)) =
      (σ.prod (stdGaussian F)).withDensity (fun u => ENNReal.ofReal (Real.exp (ell (P u.1) (β u.1) (J.adjoint u.2)))) := by
  let : IsMarkovKernel ((Kernel.const H (stdGaussian E)).withDensity
    (fun h y => ENNReal.ofReal (Real.exp (ell (P h) (β h) y)))) := retainedKernel_markov P hβ hβ₀
  let D := fun u : H×E => ENNReal.ofReal (Real.exp (ell (P u.1) (β u.1) u.2))
  have hm : Measurable D := (parametric_ell_measurable P hβ).exp.ennreal_ofReal
  have h := Measure.compProd_withDensity (μ:=σ) (κ:=Kernel.const H (stdGaussian E))
    (g:=fun h y => D (h,y)) hm
  rw [Measure.compProd_const] at h
  change σ ⊗ₘ retainedKernel P β = (σ.prod (stdGaussian E)).withDensity D at h
  rw [h]
  exact actual_array_likelihood σ J hJ hm


end
end ColdStartV13.ActualWarmHistory
