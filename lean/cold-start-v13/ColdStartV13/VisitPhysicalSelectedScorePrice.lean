import ColdStartV13.VisitSelectedSourceScorePrice
import ColdStartV13.VisitPhysicalSelectedOperator
import ColdStartV13.VisitActualSpareSpectralTail

namespace ColdStartV13.VisitPhysicalSelectedScorePrice
open MeasureTheory ProbabilityTheory Filter Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitSelectedSpectralTransport ColdStartV13.VisitSelectedSourceScorePrice
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open ColdStartV13.VisitMatrixPositionCutoff (scoreCost)
open ColdStartV13.VisitPhysicalSelectedOperator ColdStartV13.VisitActualSpareSpectralTail
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitSpectralTailDecay
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open scoped RealInnerProductSpace ContDiff Gradient ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Op" => (X →L[ℝ] X)

theorem actual_physical_selected_hQ (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi] (A J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχB : ∀ p,0≤χ p ∧ χ p≤1)
    {C L : ℝ} (hC : 0≤C) (hL : 1≤L) (hd : 0<dimension I)
    (hdl : log (dimension I)≤L) (hvl : log v≤L)
    (hHi : ∀ x, κhi x = retainedLaw (κ x) (absoluteGain c v)) :
    let β := absoluteGain c v
    let U := relativeJointLog κ A β
    let G := fun p => Function.uncurry (relativeJointLog κ A (exp (-ouPrecisionClock c v p)*β))
    let w := fun p => momScore (G p)
    let μ := ν ⊗ₘ κhi
    let f := fun z : S => upperPositionScore U z.1 z.2
    let B := fun z : S => scoreCost (gradient (fun x => U x z.2)) (selectedBlock w c a v χ z.2) z.1
    ContDiff ℝ 2 (Function.uncurry U) → (∀ p∈Icc a (a+1), ContDiff ℝ 2 (G p)) →
    StronglyMeasurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) → MemLp f 2 μ →
    (∫⁻ z, ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ) ≤ ENNReal.ofReal ((2:ℝ)^(L*C)) →
    Integrable B μ ∧ (∫ z, B z ∂μ) ≤ ((threshold (C+8) L v)^2+2)*(∫ z, ‖f z‖^2 ∂μ)
      +8*(2:ℝ)^(-4*L) := by
  intro β U G w μ f B hU hG hD h2 hM
  let : MeasurableSpace Op := borel Op
  let : BorelSpace Op := ⟨rfl⟩
  have hav : a+1<v := by linarith [hv.1]
  have hN := spectral_tail_negligible_log (show 0≤C+8 by linarith) hL
    (show 10≤v by linarith) hvl hd hdl
  apply selected_source_score_price ν κhi U hU J hJ w c a v χ (fun p => (hχB p).2) hD hC (by linarith) _ h2 hM
  apply ae_of_all
  intro x
  have he : ∀ o, selectedBlock w c a v χ o x =
      VisitPhysicalMomentumLower.physicalClockOperator (κ x) χ c a (a+1) v o :=
    selected_block_eq_physical_operator κ A hc hc' ha hav.le χ hχ (fun p => (hχB p).1) hG x
  simp_rw [he]
  rw [hHi x,show retainedLaw (κ x) (absoluteGain c v) = physicalMomentumLaw (κ x) c v from
    (physical_law_is_absolute_observation (κ x) c v).symm]
  have hT := actual_spare_spectral_fourth (κ x) hχ hχB hc hc' ha (by linarith : a≤a+1) hav
    (by linarith) hd hN.1
  exact hT.trans (ENNReal.ofReal_le_ofReal hN.2)

end
end ColdStartV13.VisitPhysicalSelectedScorePrice
