import ColdStartV13.VisitSelectedSpectralTransport
import ColdStartV13.VisitActualMatrixAdjoint
import ColdStartV13.VisitMatrixPositionCutoff

namespace ColdStartV13.VisitSelectedSourceScorePrice
open MeasureTheory ProbabilityTheory Filter Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitSelectedSpectralTransport
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open ColdStartV13.VisitMatrixPositionCutoff (scoreCost)
open private cont_grad from ColdStartV13.VisitActualMatrixAdjoint
open scoped RealInnerProductSpace ContDiff Gradient ENNReal
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)

theorem selected_source_score_price (ν : Measure X) [IsProbabilityMeasure ν]
    (K : Kernel X X) [IsMarkovKernel K] (U : X → X → ℝ)
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (J : X → ℝ) (hJ : ContDiff ℝ 1 J)
    (w : ℝ → S → X) (c a v : ℝ) (χ : ℝ → ℝ) (hχ : ∀ p, χ p ≤ 1)
    (hD : StronglyMeasurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2))
    {b C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hTail : ∀ᵐ x ∂ν,
      (∫⁻ o in {o | b < ‖selectedBlock w c a v χ o x‖},
        ENNReal.ofReal (‖selectedBlock w c a v χ o x‖^4) ∂K x) ≤ ENNReal.ofReal ((2:ℝ)^(-L*(C+8)))) :
    let μ := ν ⊗ₘ K
    let f := fun z : S => upperPositionScore U z.1 z.2
    let B := fun z : S => scoreCost (gradient (fun x => U x z.2)) (selectedBlock w c a v χ z.2) z.1
    MemLp f 2 μ →
    (∫⁻ z, ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ) ≤ ENNReal.ofReal ((2:ℝ)^(L*C)) →
    Integrable B μ ∧ (∫ z, B z ∂μ) ≤ (b^2+2)*(∫ z, ‖f z‖^2 ∂μ)+8*(2:ℝ)^(-4*L) := by
  intro μ f B h2 hm
  have he : f = posScore (Function.uncurry U) := funext fun z =>
    (posScore_eq_gradient _ _ (hU.differentiable (by decide) z)).symm
  have hf : Measurable f := he ▸ (posScore_smooth _ hU).continuous.measurable
  let F := fun z : S => ‖f z-gradient J z.1‖^4
  have hF : Measurable F := ((hf.sub ((cont_grad hJ).measurable.comp measurable_fst)).norm.pow_const 4)
  have h0 : 0 ≤ᵐ[μ] F := ae_of_all _ fun z => by unfold F; positivity
  have h4 : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h0).mpr (hm.trans_lt ENNReal.ofReal_lt_top)⟩
  have hM : (∫ z, F z ∂μ) ≤ (2:ℝ)^(L*C) := by
    apply (ENNReal.ofReal_le_ofReal_iff (show 0≤(2:ℝ)^(L*C) by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal h4 h0]
    exact hm
  exact joint_score_negligible ν K _ (selected_clock_norm_measurable w c a v χ hχ hD)
    (fun _ => norm_nonneg _) f hf (gradient J) (h2.integrable_norm_pow (p:=2) (by norm_num)) h4
    hC hL hM hTail

end
end ColdStartV13.VisitSelectedSourceScorePrice
