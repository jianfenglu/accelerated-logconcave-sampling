import ColdStartV13.VisitGaussianV0704Step80TransportTest
import Mathlib.Probability.Distributions.Gaussian.Multivariate

namespace ColdStartV13.VisitGaussianV0704Step81GaussianTestAverage
open MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

def eval (γ : Measure E) (f : E→ᵇℝ) (a : E) (b c : ℝ) (x : E) : ℝ :=
  ∫ z,f (a+b • x+c • z) ∂γ

private theorem int (γ : Measure E) [IsProbabilityMeasure γ] (f : E→ᵇℝ) (a : E) (b c : ℝ) (x : E) :
    Integrable (fun z=>f (a+b • x+c • z)) γ :=
  Integrable.of_bound (f.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun z=>f.norm_coe_le_norm _)

theorem uniform (γ : Measure E) [IsProbabilityMeasure γ] (f : E→ᵇℝ) (a : E) (b c : ℝ) (x : E) :
    ‖eval γ f a b c x‖≤‖f‖ := by
  have h := norm_integral_le_integral_norm (μ:=γ) (fun z=>f (a+b • x+c • z))
  refine h.trans ?_
  have hI := (int γ f a b c x).norm
  have H := integral_mono hI (integrable_const ‖f‖) (fun z=>f.norm_coe_le_norm (a+b • x+c • z))
  simpa only [integral_const,probReal_univ,one_smul] using H

/-- Same noise in the two evaluation points. Both entering-center
differences and latent differences can be tested without a
dimension factor or a choice of Gaussian coupling. -/
theorem shift (γ : Measure E) [IsProbabilityMeasure γ] (f : E→ᵇℝ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (a a' : E) (b c : ℝ) (x x' : E) :
    |eval γ f a b c x-eval γ f a' b c x'|≤(L:ℝ)*‖(a-a')+b • (x-x')‖ := by
  rw [←Real.norm_eq_abs,eval,eval,←integral_sub (int γ f a b c x) (int γ f a' b c x')]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H (z : E) : ‖f (a+b • x+c • z)-f (a'+b • x'+c • z)‖≤
      (L:ℝ)*‖(a-a')+b • (x-x')‖ := by
    have h := hf.norm_sub_le (a+b • x+c • z) (a'+b • x'+c • z)
    have he : (a+b • x+c • z)-(a'+b • x'+c • z)=(a-a')+b • (x-x') := by
      rw [smul_sub];abel
    simpa only [he] using h
  have hI : Integrable (fun z=>‖f (a+b • x+c • z)-f (a'+b • x'+c • z)‖) γ :=
    ((int γ f a b c x).sub (int γ f a' b c x')).norm
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hI (integrable_const _) H

theorem lip (γ : Measure E) [IsProbabilityMeasure γ] (f : E→ᵇℝ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (a : E) (b c : ℝ) :
    LipschitzWith (L*‖b‖₊) (eval γ f a b c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := shift γ f hf a a b c x y
  simp only [sub_self,zero_add,norm_smul,Real.norm_eq_abs,dist_eq_norm,
    NNReal.coe_mul,coe_nnnorm,←mul_assoc] at h ⊢
  exact h

def bounded (γ : Measure E) [IsProbabilityMeasure γ] (f : E→ᵇℝ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (a : E) (b c : ℝ) : E→ᵇℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (eval γ f a b c) (lip γ f hf a b c).continuous
    ‖f‖ (uniform γ f a b c)

theorem coe_bounded (γ : Measure E) [IsProbabilityMeasure γ] (f : E→ᵇℝ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (a : E) (b c : ℝ) :
    ⇑(bounded γ f hf a b c)=eval γ f a b c := rfl

end
end ColdStartV13.VisitGaussianV0704Step81GaussianTestAverage
#print axioms ColdStartV13.VisitGaussianV0704Step81GaussianTestAverage.shift
#print axioms ColdStartV13.VisitGaussianV0704Step81GaussianTestAverage.lip
