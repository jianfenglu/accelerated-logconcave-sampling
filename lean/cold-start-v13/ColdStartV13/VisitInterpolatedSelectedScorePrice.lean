import ColdStartV13.VisitSelectedSourceScorePrice
import ColdStartV13.VisitInterpolatedSelectedOperator
import ColdStartV13.VisitActualInterpolatedSpectralTail

namespace ColdStartV13.VisitInterpolatedSelectedScorePrice
open MeasureTheory ProbabilityTheory Filter Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitSelectedSpectralTransport ColdStartV13.VisitSelectedSourceScorePrice
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open ColdStartV13.VisitMatrixPositionCutoff (scoreCost)
open ColdStartV13.VisitInterpolatedSelectedOperator ColdStartV13.VisitActualInterpolatedSpectralTail
open ColdStartV13.VisitInterpolatedMomentumLaw ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitInterpolatedMomentumLower
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitSpectralTailDecay
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open scoped RealInnerProductSpace ContDiff Gradient ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Op" => (X →L[ℝ] X)

theorem actual_interpolated_selected_hQ (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi] (A J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    {k h a v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (hWin : h*(v+2)≤3/2)
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχB : ∀ p,0≤χ p ∧ χ p≤1)
    {C L : ℝ} (hC : 0≤C) (hL : 1≤L) (hd : 0<dimension I)
    (hdl : log (dimension I)≤L) (hvl : log v≤L)
    (hHi : ∀ x, κhi x = retainedLaw (normalizedKernel κ k h x) (scaledGain k h v)) :
    let K' := normalizedKernel κ k h
    let β := scaledGain k h v
    let U := relativeJointLog K' A β
    let G := fun p => Function.uncurry (relativeJointLog K' A (exp (-ouPrecisionClock 0 v p)*β))
    let w := fun p => momScore (G p)
    let μ := ν ⊗ₘ κhi
    let f := fun z : S => upperPositionScore U z.1 z.2
    let B := fun z : S => scoreCost (gradient (fun x => U x z.2)) (selectedBlock w 0 a v χ z.2) z.1
    ContDiff ℝ 2 (Function.uncurry U) → (∀ p∈Icc a (a+1), ContDiff ℝ 2 (G p)) →
    StronglyMeasurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) → MemLp f 2 μ →
    (∫⁻ z, ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ) ≤ ENNReal.ofReal ((2:ℝ)^(L*C)) →
    Integrable B μ ∧ (∫ z, B z ∂μ) ≤ ((threshold (C+8) L v)^2+2)*(∫ z, ‖f z‖^2 ∂μ)
      +8*(2:ℝ)^(-4*L) := by
  intro K' β U G w μ f B hU hG hD h2 hM
  let : MeasurableSpace Op := borel Op
  let : BorelSpace Op := ⟨rfl⟩
  have hav : a+1<v := by linarith [hv.1]
  have hN := spectral_tail_negligible_log (show 0≤C+8 by linarith) hL
    (show 10≤v by linarith) hvl hd hdl
  apply selected_source_score_price ν κhi U hU J hJ w 0 a v χ (fun p => (hχB p).2) hD hC (by linarith) _ h2 hM
  apply ae_of_all
  intro x
  have he : ∀ o, selectedBlock w 0 a v χ o x =
      interpolatedClockOperator (κ x) χ k h a (a+1) v o :=
    fun o => selected_block_eq_interpolated_operator κ A hk hk' hh hh' ha hav.le hWin χ hχ (fun p => (hχB p).1) x o hG
  simp_rw [he]
  rw [hHi x,normalizedKernel_apply, show retainedLaw (normalizedPrior (κ x) k h) (scaledGain k h v) =
    interpolatedLaw (κ x) k h v from (interpolated_law_eq_gainLaw (κ x) hk (by linarith)).symm]
  have hT := actual_interpolated_spectral_fourth (κ x) hχ hχB hk hk' hh hh' ha (by linarith : a≤a+1) hav
    (by linarith) hWin hd hN.1
  exact hT.trans (ENNReal.ofReal_le_ofReal hN.2)

end
end ColdStartV13.VisitInterpolatedSelectedScorePrice
