import ColdStartV13.VisitPathMoments
import ColdStartV13.GainActualForwardClock

/-! Exact fresh cube center and score belong to the L² space of the
original retained history and Gaussian tape. No high derivative
integrability is implied by the finite-moment result. -/
namespace ColdStartV13.FreshIdealLp
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitPathAccuracy ColdStartV13.VisitPathMoments
open ColdStartV13.VisitCenterTelescope ColdStartV13.VisitCenterWasserstein
open ColdStartV13.V13PosteriorTransport ColdStartV13.TransportFromLSI
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianObservationTwo
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GainActualForwardClock
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private theorem force_memLp {Ω : Type*} [MeasurableSpace Ω] (H : Measure Ω)
    [IsProbabilityMeasure H] (Y : Ω→E) (hY : MemLp Y 2 H)
    (f : E→E) {L : ℝ≥0} (hL : LipschitzWith L f) :
    MemLp (fun z => f (Y z)) 2 H := by
  have hC : LipschitzWith L (fun x : E => f x-f 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm,sub_sub_sub_cancel_right] using hL.dist_le_mul x y
  have hm := hC.comp_memLp (sub_self (f 0)) hY
  convert hm.add (memLp_const (f 0)) using 1
  funext z
  simp

set_option maxHeartbeats 800000 in
private theorem center_full_moments {U : E→ℝ} {κ a r b : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hb : 0≤b) (hb1 : b≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀≤U x)
    (m : Measure E) [IsProbabilityMeasure m] (hm : MemLp (id : E→E) 2 m) :
    let p := gibbs (scaledPotential U a)
    let : IsProbabilityMeasure p := gibbs_probability (scaled_integrable ha
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
    MemLp (id : E→E) 2 ((centerKernel p r b) ∘ₘ m) := by
  intro p hp
  let := hp
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  let : IsMarkovKernel (centerKernel p r b) :=
    Kernel.IsMarkovKernel.map _ (measurable_center_update r b)
  refine kernel_memLp _ m hm (center_anchor p hr b) (fun x => ?_)
  rw [centerKernel_apply p hr,centerKernel_apply p hr]
  exact center_channel_nonexpansive hk ha hr hr1 hb hb1 hsc
    (hU.differentiable one_ne_zero) hLip x₀ hmode x 0

set_option maxHeartbeats 800000 in
/-- Conditional fresh-center law and actual history/tape mixing give
finite L² of the source center and genuine normalized Gibbs force.
For the v13 ordered-gain read, use `FreshIdealGaussianRead` for the
point law and rewrite the force with `orderedForce_eq_read`. -/
theorem actual_center_force_L2 {Ω : Type*} [MeasurableSpace Ω] {U : E→ℝ} {κ a r t θ : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1) (hg : t^2+θ^2<1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀≤U x)
    (H : Measure Ω) [IsProbabilityMeasure H]
    (m : Measure E) [IsProbabilityMeasure m] (hm : MemLp (id : E→E) 2 m)
    {pick : Ω→E×(E×E)} (hPick : MeasurePreserving pick H (m.prod (gaussianPair E)))
    {B : E×(E×E)→E} (hB : Measurable B) :
    let F := scaledPotential U a
    let p := gibbs F
    let : IsProbabilityMeasure p := gibbs_probability (scaled_integrable ha
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
    let q := r*Real.sqrt (1-t^2-θ^2)
    (∀ x, (gaussianPair E).map (fun z => B (x,z)) =
      centerKernel p r (t^2+θ^2) x) →
    MemLp (B ∘ pick) 2 H ∧
    MemLp (fun z => meanForce (gibbs F) F q (B (pick z))) 2 H := by
  intro F p hp q hOut
  let := hp
  let K := centerKernel p r (t^2+θ^2)
  have hK : readKernel (gaussianPair E) B=K := by
    ext x s hs
    rw [readKernel_apply _ hB,hOut]
  have hLaw : H.map (B ∘ pick) = K ∘ₘ m := by
    rw [← Measure.map_map hB hPick.measurable,hPick.map_eq,← readKernel_mix m _ hB,hK]
  have hb : 0≤t^2+θ^2 := by positivity
  have hY := center_full_moments hk ha hr hr1 hb hg.le hU hsc hLip x₀ hmode m hm
  have hC : MemLp (B ∘ pick) 2 H := by
    change MemLp (id : E→E) 2 (K ∘ₘ m) at hY
    rw [← hLaw] at hY
    exact hY.comp_of_map (hB.comp hPick.measurable).aemeasurable
  have hq : 0<q := mul_pos hr (Real.sqrt_pos.2 (by linarith))
  have hq1 : q≤1 := calc
    _ ≤ r*1 := mul_le_mul_of_nonneg_left (by
      calc
        Real.sqrt (1-t^2-θ^2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one) hr.le
    _ ≤ 1 := by simpa using hr1
  exact ⟨hC,force_memLp H (B ∘ pick) hC _ (actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq hq1)⟩

end
end ColdStartV13.FreshIdealLp

#print axioms ColdStartV13.FreshIdealLp.actual_center_force_L2
