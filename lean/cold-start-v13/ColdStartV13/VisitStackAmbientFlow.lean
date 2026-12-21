import ColdStartV13.VisitStackAmbientCurvature
import ColdStartV13.PosteriorHessianContinuity

namespace ColdStartV13.VisitStackAmbientFlow
open Set MeasureTheory
open ColdStartV13.VisitStackAmbientCurvature ColdStartV13.PosteriorHessianContinuity
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.GaussianSobolev (V)
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- Continuity of the literal positive radius and center along the
oscillator suffices for the genuine integral in H_*. The proof uses
joint radius-position continuity, not separate continuity or any
assumption on unweighted Hessian derivatives at radius zero. -/
theorem physical_flow_integrable {U : E→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hsc : StrongConvexOn univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (f : ℝ→Point d) {c : ℝ} (hc : 0≤c)
    (hf : ContinuousOn (fun t=>((f t).radius,(f t).atPosition)) (Icc 0 c)) (v : E) :
    IntervalIntegrable (fun t=>energy U a (f t) v) volume 0 c := by
  let μ := gibbs (scaledPotential U a)
  have hi := gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hd.continuous x₀ hmode
  let _ : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable ha hi)
  apply ContinuousOn.intervalIntegrable_of_Icc hc
  intro t ht
  let g := fun s=>((f s).radius,(f s).atPosition)
  have h := (smoothed_hessian_continuousAt μ (g t) (f t).pos).comp_continuousWithinAt (hf t ht)
  exact (h.clm_apply continuousWithinAt_const).clm_apply continuousWithinAt_const

#print axioms physical_flow_integrable
end
end ColdStartV13.VisitStackAmbientFlow
