import ColdStartV13.V13SignedAngularProductDiv
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularProductDiv
open ColdStartV13.GibbsCurvature
open private ColdStartV13.GaussianSobolev.partition_integrable from ColdStartV13.GaussianSobolev
namespace ColdStartV13.SignedAngularPointwiseDiv
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "W" => E×E

omit [DecidableEq ι] in
theorem positive_gaussian : (stdGaussian (V ι)).IsOpenPosMeasure:=by
  rw [←gaussian_eq_stdGaussian]
  exact (absolutelyContinuous_tilted (ColdStartV13.GaussianSobolev.partition_integrable (ι:=ι))).isOpenPosMeasure

/-- Continuous material derivatives satisfying the compact Gaussian
adjoint identity are the original divergence everywhere, so the
calibration may be integrated along prefixes at each single seed. -/
theorem pointwise_of_compact (f:W→ℝ) (U:W→W)
    (hf:Continuous f) (hU:ContDiff ℝ 1 U)
    (H:∀φ:W→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→
      (∫w,φ w*f w ∂γ₂ ι)=∫w,fderiv ℝ φ w (U w) ∂γ₂ ι) :
    f=div U :=by
  have h:=ae_eq_div f U hf hU H
  let : (stdGaussian E).IsOpenPosMeasure:=positive_gaussian
  have : (γ₂ ι).IsOpenPosMeasure:=inferInstanceAs ((stdGaussian E).prod (stdGaussian E)).IsOpenPosMeasure
  exact Measure.eq_of_ae_eq h hf (div_cont U hU)
end
end ColdStartV13.SignedAngularPointwiseDiv
#print axioms ColdStartV13.SignedAngularPointwiseDiv.pointwise_of_compact

