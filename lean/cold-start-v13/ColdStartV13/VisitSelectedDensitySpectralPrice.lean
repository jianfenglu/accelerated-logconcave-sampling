import ColdStartV13.VisitPhysicalSelectedScorePrice
import ColdStartV13.VisitInterpolatedSelectedScorePrice
import ColdStartV13.VisitActualUpperPositionPriceInputs

/-! The full Appendix B spectral term under its stated physical density
and global centred fourth moment, for both physical observation families.
In particular no upper-score L² input is retained. -/
namespace ColdStartV13.VisitSelectedDensitySpectralPrice
open MeasureTheory ProbabilityTheory Set Real Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open ColdStartV13.VisitMatrixPositionCutoff (scoreCost)
open ColdStartV13.VisitPhysicalSelectedScorePrice ColdStartV13.VisitInterpolatedSelectedScorePrice
open ColdStartV13.VisitInterpolatedSelectedOperator
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitSpectralTailDecay
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open ColdStartV13.VisitScaledPrecisionGain
open scoped ContDiff Gradient ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)

omit [DecidableEq I] in
theorem upper_score_L2_from_density (μ : Measure S) [IsProbabilityMeasure μ]
    (U : X → X → ℝ) (hU : ContDiff ℝ 2 (Function.uncurry U))
    (q : S→ℝ≥0∞) (hμ : μ = ((volume : Measure X).prod volume).withDensity q)
    {ρ B₀ : ℝ} (hρ : 0<ρ) (hB₀ : 0≤B₀)
    (hGauss : ∀ᵐ z ∂(volume : Measure X).prod volume, q z ≤ ENNReal.ofReal (B₀*exp (-ρ*‖z‖^2)))
    (n : ℕ) (D : ℝ) (hScore : ∀ z, ‖fderiv ℝ (Function.uncurry U) z‖≤D*(1+‖z‖)^n) :
    MemLp (fun z : S => upperPositionScore U z.1 z.2) 2 μ := by
  let f := fun z : S => upperPositionScore U z.1 z.2
  let P := siteGradient (VisitRelativeScoreSlots.left (M:=X) (P:=X))
  have he : f = posScore (Function.uncurry U) := funext fun z =>
    (posScore_eq_gradient _ _ (hU.differentiable (by decide) z)).symm
  have hm : StronglyMeasurable f := he ▸ (posScore_smooth _ hU).continuous.stronglyMeasurable
  have hMom : ExponentialSquareMoment.HasMoment μ := hμ ▸
    VisitAdjointDensityMoment.pair_density_exponential_moment hρ hB₀ q hGauss
  apply PolynomialMoment.memLp_two_of_growth hMom hm.aestronglyMeasurable (C:=‖P‖*D) n
  apply ae_of_all
  intro z
  change ‖f z‖ ≤ _
  rw [he]
  exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hScore z) (norm_nonneg P)).trans_eq (by ring))

theorem physical_density_selected_hQ (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi] (A J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχB : ∀ p,0≤χ p ∧ χ p≤1)
    {C L : ℝ} (hC : 0≤C) (hL : 1≤L) (hd : 0<dimension I)
    (hdl : log (dimension I)≤L) (hvl : log v≤L)
    (hHi : ∀ x, κhi x = retainedLaw (κ x) (absoluteGain c v))
    (q : S→ℝ≥0∞) (hμ : ν ⊗ₘ κhi = ((volume : Measure X).prod volume).withDensity q)
    {ρ B₀ : ℝ} (hρ : 0<ρ) (hB₀ : 0≤B₀)
    (hGauss : ∀ᵐ z ∂(volume : Measure X).prod volume, q z ≤ ENNReal.ofReal (B₀*exp (-ρ*‖z‖^2)))
    (n : ℕ) (D : ℝ) :
    let β := absoluteGain c v
    let U := relativeJointLog κ A β
    let G := fun p => Function.uncurry (relativeJointLog κ A (exp (-ouPrecisionClock c v p)*β))
    let w := fun p => momScore (G p)
    let μ := ν ⊗ₘ κhi
    let f := fun z : S => upperPositionScore U z.1 z.2
    let B := fun z : S => scoreCost (gradient (fun x => U x z.2)) (selectedBlock w c a v χ z.2) z.1
    ContDiff ℝ 2 (Function.uncurry U) → (∀ p∈Icc a (a+1), ContDiff ℝ 2 (G p)) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖≤D*(1+‖z‖)^n) →
    (∫⁻ z, ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ) ≤ ENNReal.ofReal ((2:ℝ)^(L*C)) →
    Integrable B μ ∧ (∫ z, B z ∂μ) ≤ ((threshold (C+8) L v)^2+2)*(∫ z, ‖f z‖^2 ∂μ)
      +8*(2:ℝ)^(-4*L) := by
  intro β U G w μ f B hU hG hD hScore hM
  apply actual_physical_selected_hQ ν κ κhi A J hJ hc hc' ha hv χ hχ hχB hC hL hd hdl hvl hHi
    hU hG hD.stronglyMeasurable _ hM
  exact upper_score_L2_from_density μ U hU q hμ hρ hB₀ hGauss n D hScore

theorem interpolated_density_selected_hQ (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi] (A J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    {k h a v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (hWin : h*(v+2)≤3/2)
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχB : ∀ p,0≤χ p ∧ χ p≤1)
    {C L : ℝ} (hC : 0≤C) (hL : 1≤L) (hd : 0<dimension I)
    (hdl : log (dimension I)≤L) (hvl : log v≤L)
    (hHi : ∀ x, κhi x = retainedLaw (normalizedKernel κ k h x) (scaledGain k h v))
    (q : S→ℝ≥0∞) (hμ : ν ⊗ₘ κhi = ((volume : Measure X).prod volume).withDensity q)
    {ρ B₀ : ℝ} (hρ : 0<ρ) (hB₀ : 0≤B₀)
    (hGauss : ∀ᵐ z ∂(volume : Measure X).prod volume, q z ≤ ENNReal.ofReal (B₀*exp (-ρ*‖z‖^2)))
    (n : ℕ) (D : ℝ) :
    let K' := normalizedKernel κ k h
    let β := scaledGain k h v
    let U := relativeJointLog K' A β
    let G := fun p => Function.uncurry (relativeJointLog K' A (exp (-ouPrecisionClock 0 v p)*β))
    let w := fun p => momScore (G p)
    let μ := ν ⊗ₘ κhi
    let f := fun z : S => upperPositionScore U z.1 z.2
    let B := fun z : S => scoreCost (gradient (fun x => U x z.2)) (selectedBlock w 0 a v χ z.2) z.1
    ContDiff ℝ 2 (Function.uncurry U) → (∀ p∈Icc a (a+1), ContDiff ℝ 2 (G p)) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖≤D*(1+‖z‖)^n) →
    (∫⁻ z, ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ) ≤ ENNReal.ofReal ((2:ℝ)^(L*C)) →
    Integrable B μ ∧ (∫ z, B z ∂μ) ≤ ((threshold (C+8) L v)^2+2)*(∫ z, ‖f z‖^2 ∂μ)
      +8*(2:ℝ)^(-4*L) := by
  intro K' β U G w μ f B hU hG hD hScore hM
  apply actual_interpolated_selected_hQ ν κ κhi A J hJ hk hk' hh hh' ha hv hWin χ hχ hχB hC hL hd hdl hvl hHi
    hU hG hD.stronglyMeasurable _ hM
  exact upper_score_L2_from_density μ U hU q hμ hρ hB₀ hGauss n D hScore

end
end ColdStartV13.VisitSelectedDensitySpectralPrice
