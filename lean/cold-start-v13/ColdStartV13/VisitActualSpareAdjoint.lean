import ColdStartV13.VisitActualSpareSpectralTail
import ColdStartV13.VisitSpectralTailDecay
import ColdStartV13.VisitSpectralAdjointNegligible

/-! The actual spare clock-average T satisfies the score multiplier
estimate in Appendix B, with the exact explicit negligible remainder
for a fixed retained fibre. -/
namespace ColdStartV13.VisitActualSpareAdjoint
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPhysicalMomentumLower ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitActualSpareSpectralTail ColdStartV13.VisitSpectralTailDecay
open ColdStartV13.VisitSpectralAdjointNegligible ColdStartV13.VisitMatrixEntropyEndpoints
open scoped ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Ops" I:max => ((V I) →L[ℝ] V I)
variable [MeasurableSpace (Ops I)] [BorelSpace (Ops I)]

theorem actual_spare_score_multiplier (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {c a u v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hu : a ≤ u) (huv : u < v) (hLen : u-a ≤ 1) (hd : 0 < dimension I)
    {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hdl : log (dimension I) ≤ L) (hvl : log v ≤ L)
    (s : V I → V I) (j : V I)
    (hS : MemLp s 4 (physicalMomentumLaw μ c v))
    (hMoment : (∫ x, ‖s x-j‖^4 ∂physicalMomentumLaw μ c v) ≤ (2:ℝ)^(L*C)) :
    let T := physicalClockOperator μ χ c a u v
    let ν := physicalMomentumLaw μ c v
    let b := threshold (C+8) L v
    (∫ x, ‖T x‖^2 * ‖s x‖^2 ∂ν) ≤
      (b^2+2)*(∫ x, ‖s x‖^2 ∂ν)+8*(2:ℝ)^(-4*L) := by
  let T := physicalClockOperator μ χ c a u v
  let ν := physicalMomentumLaw μ c v
  let b := threshold (C+8) L v
  have : IsProbabilityMeasure ν := by
    unfold ν physicalMomentumLaw
    have : IsProbabilityMeasure (scaledPrior μ c v) := (Measure.isProbabilityMeasure_map_iff
      (show AEMeasurable (fun x : V I => absoluteGain c v • x) μ from by fun_prop)).mpr inferInstance
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hv : 10 ≤ v := by linarith
  have hC8 : 0 ≤ C+8 := by positivity
  have hNum := spectral_tail_negligible_log hC8 hL hv hvl hd hdl
  have hb : 2*v ≤ b := hNum.1
  have hTail := actual_spare_spectral_fourth μ hχ hB hc₀ hc₁ ha hu huv hLen hd hb
  have hD : (∫⁻ x in {x | b < ‖T x‖}, ENNReal.ofReal (‖T x‖^4) ∂ν) ≤
      ENNReal.ofReal ((2:ℝ)^(-L*(C+8))) :=
    hTail.trans (ENNReal.ofReal_le_ofReal hNum.2)
  have hT : Measurable T := physicalClockOperator_measurable μ hχ c a u v
  exact adjoint_negligible hT.norm (fun _ => norm_nonneg _) hS j hC (by linarith) hMoment hD

end
end ColdStartV13.VisitActualSpareAdjoint

open ColdStartV13.VisitActualSpareAdjoint
#print axioms actual_spare_score_multiplier
