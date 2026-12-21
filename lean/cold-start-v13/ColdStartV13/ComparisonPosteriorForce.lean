import ColdStartV13.ImplicitRowMap

/-! The actual posterior mean force in V13 has the source Lipschitz
constant a, so it can be used in ComparisonImpulseGrowth without an
extra analytic assumption on the individual force maps. -/
namespace ColdStartV13.ComparisonPosteriorForce

open Set MeasureTheory
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.GaussianSobolev ColdStartV13.GainFieldLipschitz
open ColdStartV13.GaussianConvolution ColdStartV13.ForceTestedFrechet
open private ColdStartV13.GainFieldLipschitz.gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem v13_meanForce_lipschitz {U : V ι → ℝ} {κ : ℝ} {a : NNReal}
    (hk : 1 ≤ κ) (ha : 0 < a) (hSC : StrongConvexOn univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let F := scaledPotential U a
    LipschitzWith a (ForceMixing.meanForce (gibbs F) F r) := by
  intro F
  have ha' : (0:ℝ) < a := ha
  have hD := hU.differentiable_one
  have hGL := lipschitz_scaled_gradient hD hLip a
  have hm : 0 < κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hk)
  let S : V ι →L[ℝ] V ι := Real.sqrt (a:ℝ) • ContinuousLinearMap.id ℝ (V ι)
  have hF : ContDiff ℝ 1 F := hU.comp S.contDiff
  have hZ : Integrable (fun z => Real.exp (-F z)) volume :=
    scaled_integrable ha' (gibbs_integrable_of_mode hm hSC hU.continuous x₀ hmode)
  let μ := gibbs F
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have hf : LipschitzWith a (gradient (smoothedPotential μ r)) :=
    ColdStartV13.GainFieldLipschitz.gradient_lipschitz_of_bounds (smoothedPotential_contDiff μ hr)
      (show 0 ≤ (a:ℝ)/(κ+a) by positivity) ha'.le
      (v13_normalized_posterior_curvature hk ha' hr hr1 hSC hD hLip x₀ hmode).2.1
  have he : ForceMixing.meanForce μ F r = gradient (smoothedPotential μ r) :=
    funext (ForceMixing.meanForce_eq_gradient_smoothed hF hGL hZ hr)
  change LipschitzWith a (ForceMixing.meanForce μ F r)
  rw [he]
  exact hf
end
end ColdStartV13.ComparisonPosteriorForce
