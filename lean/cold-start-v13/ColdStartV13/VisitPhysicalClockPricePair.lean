import ColdStartV13.VisitActualPhysicalClockPrice
import ColdStartV13.VisitActualPricedPositionPair


namespace ColdStartV13.VisitPhysicalClockPricePair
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

theorem actual_paired_adjoint_with_physical_price (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {c a v β : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hβ₀ : 0<β) (hβ : β^2<1) (hHi : ∀ x, κhi x = retainedLaw (κ x) β)
    (J A : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 1 N)
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)

    (ψ : S → V K) (hψ : MemLp ψ 2 (ν ⊗ₘ κhi)) (Q : ℝ)
    (R : X → ℝ) (hR : Continuous R) (hRpos : ∀ x, 0 < R x)
    (q : S → ℝ≥0∞) (hμ : ν ⊗ₘ κhi = ((volume : Measure X).prod volume).withDensity q)
    {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (hTail : ∀ᵐ y ∂(volume : Measure X).prod volume, q y ≤ ENNReal.ofReal (C*Real.exp (-b*‖y‖^2)))
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ J) x‖ ≤ D*(1+‖x‖)^n)
    (hDN : ∀ x i, ‖fderiv ℝ N x (std i)‖ ≤ D*(1+‖x‖)^n) :
    let μ := ν ⊗ₘ κhi
    let t := ouPrecisionClock c v
    let U := relativeJointLog κ A β
    let G := fun p => Function.uncurry (relativeJointLog κ A (Real.exp (-t p)*β))
    let M := hNRoot J hJ N
    let f := fun z : S => upperPositionScore U z.1 z.2
    let wh := fun z : S => weightedScore (κ z.1) (M z.1) β z.2
    let w := fun p => momScore (G p)
    (∀ z, q z = ENNReal.ofReal (R z.1*(stdDensity z.2*Real.exp (U z.1 z.2)))) →
    ContDiff ℝ 2 (Function.uncurry U) →
    (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖ ≤ D*(1+‖z‖)^n) →
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (G p)) →
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (w p)) →
    Measurable (fun q : ℝ×S => w q.1 q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    (∀ p ∈ Icc a (a+1), ∀ z : S, ‖w p z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n) →
    let T := fun o => selectedBlock w c a v χ o
    let H := fun z : S => hsSq (std (I:=I)) ((M z.1).comp (T z.2 z.1)) + localClockJet w c a v χ z.1 z.2
    let B := fun z : S => scoreCost (gradient (fun x => U x z.2)) (T z.2) z.1
    let Δ := fun z : S => localDiv (std (I:=I)) (gradient J) (sourceR N (T z.2)) z.1
    AEStronglyMeasurable Δ μ → Integrable (fun z => ‖Δ z‖^2) μ →
    Integrable H μ → Integrable B μ →
    (∫ z, ‖Δ z‖^2 ∂μ) ≤ 100*(∫ z, H z + B z ∂μ) →
    (∫ z, B z ∂μ) ≤ Q →
    Integrable (fun z => ⟪ψ z,Δ z⟫) μ ∧
    |∫ z, ⟪ψ z,Δ z⟫ ∂μ| ≤ √(∫ z, ‖ψ z‖^2 ∂μ)*
      √(100*((4*v^2)*((∫ z, ‖wh z‖^2 ∂μ)+4*v^2*(∫ z, ‖f z‖^2 ∂μ))+Q)) := by
  intro μ t U G M f wh w hDen hU hScore hG hW h0 h1 h2 hWG T H B Δ hm hi hh hu hΔ hQ
  have hP := actual_position_price_from_physical_density ν κ κhi hc₀ hc₁ ha hv hβ₀ hβ hHi J A hJ hPSD
    N hN χ hχM hχ R hR hRpos q hμ hb hC hTail n hD hH hDN hDen hU hScore hG hW h0 h1 h2 hWG
  exact actual_priced_position_pair μ ψ hψ J hJ N (fun o x => U x o) w c a v χ
    (∫ z, ‖wh z‖^2 ∂μ) (∫ z, ‖f z‖^2 ∂μ) Q hm hi hh hu hΔ hP hQ
end
end ColdStartV13.VisitPhysicalClockPricePair
