import ColdStartV13.VisitHardPricedEndpoint
import ColdStartV13.VisitGeneralHAugmented
import ColdStartV13.VisitGeneralSideBudget
namespace ColdStartV13.VisitGeneralSidePricedEndpoint
open ColdStartV13.VisitActualPhysicalClockPrice
open ColdStartV13.VisitActualPricedPositionPair
open ColdStartV13.VisitMatrixPositionCutoff (scoreCost localDiv)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open scoped RealInnerProductSpace Gradient
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot hNRoot_continuous)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitClockCurvatureInput (actual_clock_curvature_input)
open ColdStartV13.VisitClockPositionInput (actual_clock_position_input)
open ColdStartV13.VisitClockPositionPricing (actual_clock_position_price)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitMomentumCurvatureContraction (weightedScore)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore derivativeEnvelope)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitRetainedOUTimeBudget (fibreEnergy)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitPositionBesselMark (marks)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open scoped ContDiff ENNReal Topology
noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Op" => (X →L[ℝ] X)
local notation "Mark" => I ⊕ (I×I)
local notation "Γ" => stdGaussian X


open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity)
open ColdStartV13.VisitActualUpperDensityInputs (actual_upper_density_inputs local_polynomial)
open ColdStartV13.VisitActualUpperPositionPriceInputs (actual_upper_score_price_inputs)
open ColdStartV13.VisitActualWindowBesselPriceInputs (actual_window_bessel_price_inputs)
open ColdStartV13.VisitAdjointRootGrowth (augmented_root_polynomial)
open ColdStartV13.VisitClockPositionEnvelope (clock_position_envelope_of_polynomial)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open ColdStartV13.VisitClockPositionInput (relative_joint_likelihood_tilt)
open ColdStartV13.VisitClockCurvatureInput (weighted_momScore_eq)
open ColdStartV13.VisitActualClockPositionPricing (actual_clock_augmented_position_price)
set_option maxHeartbeats 450000
set_option maxSynthPendingDepth 16


open ColdStartV13.VisitHardActualSource ColdStartV13.VisitSelectedDensitySpectralPrice
open ColdStartV13.VisitHardClosedIdentity (endpt)
open ColdStartV13.VisitPhysicalClockPricePair
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
open ColdStartV13.VisitSpectralTailDecay (threshold)
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitRetainedPositionScore
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitInterpolatedSelectedOperator ColdStartV13.VisitHardDensityCorrection
open ColdStartV13.VisitHardCorrectionWindow (jac)
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open scoped ENNReal


open ColdStartV13.VisitRetainedKernelLaw ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity stdGaussian_eq_density)
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitHardGainSections
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitInterpolatedSelectedOperator
open ColdStartV13.VisitInterpolatedMomentumLaw ColdStartV13.VisitInterpolatedMomentumPrice
open scoped MeasureTheory ProbabilityTheory ENNReal

open Real

open ColdStartV13.VisitGeneralGainClock
theorem priced_endpoint (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {gain dg : ℝ→ℝ} {a v σ η : ℝ} (Wg : VisitGeneralGainMatrix.Chart gain dg a v σ η) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hHi : ∀x, κhi x=retainedLaw (κ x) (gain v))
    (J A : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 1 N)
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)

    (ψ : S → V K) (hψ : MemLp ψ 2 (ν ⊗ₘ κhi)) 
    (hA : Measurable A) (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {C L b C₀ Z : ℝ} (hZ₄ : 0≤Z) (hb : 0<b) (hC₀ : 0≤C₀) (hC : 0≤C) (hL : 1≤L)
    (hd : 0<dimension I) (hdl : log (dimension I)≤L) (hvl : v≤100*L+13)
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ J) x‖ ≤ D*(1+‖x‖)^n)
    (hDN : ∀ x i, ‖fderiv ℝ N x (std i)‖ ≤ D*(1+‖x‖)^n) :
    let β := gain v
    let μ := ν ⊗ₘ κhi
    let t := time gain v
    let U := relativeJointLog κ A β
    let G := fun p => Function.uncurry (relativeJointLog κ A (Real.exp (-t p)*β))
    let M := hNRoot J hJ N
    let f := fun z : S => upperPositionScore U z.1 z.2
    let wh := fun z : S => weightedScore (κ z.1) (M z.1) β z.2
    let w := fun p => momScore (G p)
    (∀ᵐ z ∂(volume : Measure X).prod volume, exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)) ≤ C₀*exp (-b*‖z‖^2)) →
    (∫⁻ z, ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ) ≤ ENNReal.ofReal Z →
    ContDiff ℝ 2 (Function.uncurry U) →
    (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖ ≤ D*(1+‖z‖)^n) →
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (G p)) →
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (w p)) →
    Measurable (fun q : ℝ×S => w q.1 q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    (∀ p ∈ Icc a (a+1), ∀ z : S, ‖w p z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n) →
    let T := fun o => VisitGeneralSelectedScore.chosen w t a χ o
    let H := fun z : S => hsSq (std (I:=I)) ((M z.1).comp (T z.2 z.1)) + VisitGeneralHField.jet w t a χ z.1 z.2
    let B := fun z : S => scoreCost (gradient (fun x => U x z.2)) (T z.2) z.1
    let Δ := fun z : S => localDiv (std (I:=I)) (gradient J) (sourceR N (T z.2)) z.1
    AEStronglyMeasurable Δ μ → Integrable (fun z => ‖Δ z‖^2) μ →
    Integrable H μ →
    (∫ z, ‖Δ z‖^2 ∂μ) ≤ 100*(∫ z, H z + B z ∂μ) →

    Integrable (fun z => ⟪ψ z,Δ z⟫) μ ∧
    |∫ z, ⟪ψ z,Δ z⟫ ∂μ| ≤ √(∫ z, ‖ψ z‖^2 ∂μ)*
      √(100*((VisitGeneralHPrice.besselFactor v σ)*((∫ z, ‖wh z‖^2 ∂μ)+(v^2/(2*σ))*(∫ z, ‖f z‖^2 ∂μ))+(((threshold (C+8) (L+VisitGeneralSelectedBudget.cap L σ η) (VisitGeneralSelectedBudget.cap L σ η))^2+2)*(∫ z, ‖f z‖^2 ∂μ)+8*((2:ℝ)^(-4*L)*(1+Z/(2:ℝ)^(L*C)))))) := by
  intro β μ t U G M f wh w hTail h4 hU hScore hG hW h0 h1 h2 hWG T H B Δ hm hi hHI hΔ
  have hvv : v∈Icc a v := ⟨by linarith [hv.1],le_rfl⟩
  have hβ : β^2<1 := by have h := (Wg.bounds hvv).1; change (gain v)^2<1; linarith
  let q := fun z : S => ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)))
  have hμ := upper_joint_density ν κhi κ A J hA hJ.continuous.measurable hν β hβ hU.continuous.measurable hHi
  have hqt : ∀ᵐ z ∂(volume : Measure X).prod volume, q z≤ENNReal.ofReal (C₀*exp (-b*‖z‖^2)) :=
    hTail.mono fun _ hz => ENNReal.ofReal_le_ofReal hz
  have hf : MemLp f 2 μ := upper_score_L2_from_density μ U hU q hμ hb hC₀ hqt n D hScore
  obtain ⟨hbI,hbB⟩ := VisitGeneralSideBudget.budget ν κ κhi A J (hJ.of_le (by decide)) Wg
    χ hχM hχ hZ₄ hC hL hd hdl hvl hHi hU hG h1.stronglyMeasurable hf h4
  have hPay := VisitGeneralHAugmented.from_density ν κ κhi Wg ha hv hHi J A hJ hPSD N hN χ hχM hχ
    (fun x=>exp (-J x)) (Real.continuous_exp.comp hJ.continuous.neg) (fun _=>exp_pos _) q hμ hb hC₀ hqt n hD
    hH hDN (fun _=>rfl) hU hScore hG hW h0 h1 h2 hWG
  exact VisitAdjointSourcePricedPair.priced_adjoint_pair μ ψ Δ H B hψ hm hi hHI hbI hΔ _ _ hPay hbB
end
end ColdStartV13.VisitGeneralSidePricedEndpoint
#print axioms ColdStartV13.VisitGeneralSidePricedEndpoint.priced_endpoint
