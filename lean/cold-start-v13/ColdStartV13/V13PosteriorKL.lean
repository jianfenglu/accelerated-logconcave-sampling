import ColdStartV13.PosteriorKL
import ColdStartV13.SmoothGibbsCurvature

/-!
# The upper posterior-KL estimate of v13

The normalized scaled Gibbs prior has a nonnegative observation
Hessian even when the original potential is only C¹ with Lipschitz
gradient. The exact Gaussian tilt/Bregman argument then proves the
upper half of Eq. (posterior-lipschitz), with no Hessian or covariance
premise. The lower transportation inequality is not included here.
-/

namespace ColdStartV13

open MeasureTheory InformationTheory GaussianConvolution GibbsCurvature

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- V13 §3, upper KL bound of Eq. (posterior-lipschitz). The posterior
fibers are those of the actual Gaussian observation of the normalized
prior with potential `x ↦ U (√a • x)`. -/
theorem v13_posterior_kl_upper {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (y y' : E) :
    let p := gibbs (scaledPotential U a)
    klDiv (posterior p r y) (posterior p r y') ≤ ENNReal.ofReal (‖y-y'‖^2/(2*r^2)) := by
  intro p
  have h := SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hr hr1 hsc hd hLip x₀ hmode
  change IsProbabilityMeasure p ∧ _ at h
  have hp := h.1
  rw [norm_sub_rev]
  refine PosteriorKL.posterior_kl_upper_of_hessian_nonneg p hr (fun z v => ?_) y y'
  exact (show 0 ≤ a/(κ+a)*‖v‖^2 by positivity).trans (h.2.1 z v).1

end
end ColdStartV13
