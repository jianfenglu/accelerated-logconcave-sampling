import ColdStartV13.VisitActualInterpolatedSpectralTail
import ColdStartV13.VisitSpectralTailDecay
import ColdStartV13.VisitSpectralAdjointNegligible

/-! The actual interpolated clock-average T satisfies the score multiplier
estimate in Appendix B, with the exact explicit negligible remainder
for a fixed retained fibre. -/
namespace ColdStartV13.VisitActualInterpolatedAdjoint
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitInterpolatedMomentumLower ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.VisitInterpolatedMomentumPrice
open ColdStartV13.VisitActualInterpolatedSpectralTail ColdStartV13.VisitSpectralTailDecay
open ColdStartV13.VisitSpectralAdjointNegligible ColdStartV13.VisitMatrixEntropyEndpoints
open scoped ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Ops" I:max => ((V I) →L[ℝ] V I)
variable [MeasurableSpace (Ops I)] [BorelSpace (Ops I)]

theorem actual_interpolated_score_multiplier (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {κ h a u v : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 128/127)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (ha : 10 ≤ a)
    (hu : a ≤ u) (huv : u < v) (hLen : u-a ≤ 1) (hWin : h*(v+2) ≤ 3/2) (hd : 0 < dimension I)
    {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hdl : log (dimension I) ≤ L) (hvl : log v ≤ L)
    (s : V I → V I) (j : V I)
    (hS : MemLp s 4 (interpolatedLaw μ κ h v))
    (hMoment : (∫ x, ‖s x-j‖^4 ∂interpolatedLaw μ κ h v) ≤ (2:ℝ)^(L*C)) :
    let T := interpolatedClockOperator μ χ κ h a u v
    let ν := interpolatedLaw μ κ h v
    let b := threshold (C+8) L v
    (∫ x, ‖T x‖^2 * ‖s x‖^2 ∂ν) ≤
      (b^2+2)*(∫ x, ‖s x‖^2 ∂ν)+8*(2:ℝ)^(-4*L) := by
  let T := interpolatedClockOperator μ χ κ h a u v
  let ν := interpolatedLaw μ κ h v
  let b := threshold (C+8) L v
  have hv : 10 ≤ v := by linarith
  have hC8 : 0 ≤ C+8 := by positivity
  have hNum := spectral_tail_negligible_log hC8 hL hv hvl hd hdl
  have hb : 2*v ≤ b := hNum.1
  have hTail := actual_interpolated_spectral_fourth μ hχ hB hκ hκ₁ hh hh₁ ha hu huv hLen hWin hd hb
  have hD : (∫⁻ x in {x | b < ‖T x‖}, ENNReal.ofReal (‖T x‖^4) ∂ν) ≤
      ENNReal.ofReal ((2:ℝ)^(-L*(C+8))) :=
    hTail.trans (ENNReal.ofReal_le_ofReal hNum.2)
  have hT : Measurable T := interpolatedClockOperator_measurable μ hχ κ h a u v
  exact adjoint_negligible hT.norm (fun _ => norm_nonneg _) hS j hC (by linarith) hMoment hD

end
end ColdStartV13.VisitActualInterpolatedAdjoint

open ColdStartV13.VisitActualInterpolatedAdjoint
#print axioms actual_interpolated_score_multiplier
