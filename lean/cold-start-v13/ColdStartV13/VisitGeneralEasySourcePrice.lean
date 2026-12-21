import ColdStartV13.VisitEasySourcePrice
import ColdStartV13.VisitGeneralHardPositionMark
import ColdStartV13.VisitGeneralHProjection
namespace ColdStartV13.VisitGeneralEasySourcePrice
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
open ColdStartV13.VisitPositionMixedScore ColdStartV13.VisitHardSourceWindow
open ColdStartV13.VisitHardActualPositionMark ColdStartV13.VisitActualEasyRead
open ColdStartV13.VisitEasyRawJet
variable [DecidableEq K]
set_option maxHeartbeats 820000 in

open ColdStartV13.VisitGeneralGainClock
theorem density_easy (ν : Measure X) [IsProbabilityMeasure ν] (κ κhi : Kernel X X)
    [IsMarkovKernel κ] [IsMarkovKernel κhi] {gain dg : ℝ→ℝ} {a v σ η : ℝ} (Wg : VisitGeneralGainMatrix.Chart gain dg a v σ η)
    (hβ₀ : 0<(gain v)) (hβ : (gain v)^2<1) (hHi : ∀x, κhi x=retainedLaw (κ x) (gain v))
    (J A : X→ℝ) (hJ : ContDiff ℝ 2 J) (hPSD : ∀x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : X→V K→L[ℝ]X) (hN : ContDiff ℝ 1 N) (hNop : ∀x,‖N x‖≤1)
    (ψ : S→V K) (φ : ℝ→S→V K) (hφ : VisitGeneralActualEasyRead.ProjectedMark ν κhi a (VisitGeneralGainClock.time gain v) ψ φ)
    (hfm : Measurable (fun s : ℝ×S => fderiv ℝ (φ s.1) s.2))
    (hfc : ∀p∈Icc a (a+1), Differentiable ℝ (φ p))
    (q : S→ℝ≥0∞) (hμ : ν ⊗ₘ κhi = ((volume : Measure X).prod volume).withDensity q)
    {b C : ℝ} (hb : 0<b) (hC : 0≤C) (hTail : ∀ᵐ z ∂(volume : Measure X).prod volume,
      q z≤ENNReal.ofReal (C*exp (-b*‖z‖^2)))
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (hH : ∀x, ‖fderiv ℝ (fderiv ℝ J) x‖≤D*(1+‖x‖)^n)
    (hDN : ∀x i, ‖fderiv ℝ N x (std i)‖≤D*(1+‖x‖)^n) :
    let μ := ν ⊗ₘ κhi
    let t := VisitGeneralGainClock.time gain v
    let U := relativeJointLog κ A (gain v)
    let G := fun p => Function.uncurry (relativeJointLog κ A (exp (-t p)*(gain v)))
    let f := fun z : S => upperPositionScore U z.1 z.2
    let M := hNRoot J hJ N
    let wh := fun z : S => weightedScore (κ z.1) (M z.1) (gain v) z.2
    let w := fun p => momScore (G p)
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    (∀z, q z=ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)))) →
    ContDiff ℝ 2 (Function.uncurry U) → (∀z, ‖fderiv ℝ (Function.uncurry U) z‖ ≤ D*(1+‖z‖)^n) →
    (∀p∈Icc a (a+1), ContDiff ℝ 2 (G p)) →
    Measurable (Function.uncurry w) →
    Measurable (fun s : ℝ×S => fderiv ℝ (w s.1) s.2) →
    (∫p, |∫z, easy G N φ p z ∂retainedLower μ (t p)| ∂ζ) ≤
      (√(v^2/σ/2)*√(∫z, ‖f z‖^2 ∂μ)+√(∫z, ‖wh z‖^2 ∂μ))*(√(v^2/σ/2)*√(∫z, ‖ψ z‖^2 ∂μ)) := by
  intro μ t U G f M wh w ζ hDen hU hScore hG hw hmD
  let R := fun x => exp (-J x)
  have hR : Continuous R := Real.continuous_exp.comp hJ.continuous.neg
  have hRpos (x : X) : 0<R x := exp_pos _
  have hM : Continuous M := hNRoot_continuous J hJ hPSD N hN
  let CM := 1+D+(Fintype.card I : ℝ)*D^2
  have hCM : 0≤CM := by unfold CM; positivity
  have hMG : ∀ x, ‖M x‖ ≤ CM*(1+‖x‖)^n := augmented_root_polynomial J hJ hPSD N n hD hD hH hDN
  obtain ⟨hCond,_⟩ := actual_upper_density_inputs U hU R hR hRpos q hDen hb hC hTail n hD hScore
  have hκ (x : X) : κhi x = (stdGaussian X).tilted (U x) :=
    (hHi x).trans (relative_joint_likelihood_tilt κ A hβ x).2
  obtain ⟨hSw,hLw,_,_,_⟩ := actual_upper_score_price_inputs ν κhi U hU hκ M hM q hμ hb hC hTail
    hCond n n hD hCM hScore hMG
  have he : (fun z : S => M z.1 (momScore (Function.uncurry U) z)) = wh :=
    funext fun z => weighted_momScore_eq κ A (gain v) M z (hU.differentiable (by decide) z)
  rw [he] at hSw hLw

  have htM : Measurable t := measurable_const.sub (Real.measurable_log.comp Wg.measurable)
  have htP (p : ℝ) (hp : p∈Icc a (a+1)) := (VisitGeneralGainClock.attenuation Wg.toWindow hp).1
  have huu := VisitGeneralHardPositionMark.actual_position_mark ν κ κhi A t htP hβ₀ hβ hHi R hR hRpos q hμ hb hC hTail n hD hDen hU hScore hG
  have hLo := VisitGeneralHProjection.curvature ν κ κhi Wg hβ₀ hβ hHi A M hSw hLw
    ((ae_restrict_mem measurableSet_Icc).mono fun p hp => ⟨hG p hp,
      ((hM.comp continuous_fst).clm_apply (momScore_smooth _ (hG p hp)).continuous).stronglyMeasurable⟩)
  apply VisitGeneralActualEasyRead.actual_easy_retained ν κhi J hJ hPSD N hN hNop G f ψ φ Wg.toWindow htM huu hφ _
    hw hG _ hLo
  intro p hp
  have hm := (VisitEasyRawJet.jet_meas N hN w φ hw hmD hfm).comp
    (measurable_const (a:=p) |>.prodMk (measurable_id (α:=S)))
  have he (z : S) := VisitEasyRawJet.jet_eq G N hN.differentiable_one φ p z
    ((momScore_smooth _ (hG p hp)).differentiable_one z) (hfc p hp z)
  change Measurable (easy G N φ p)
  exact (show VisitEasyRawJet.jet N w φ p = easy G N φ p from funext he) ▸ hm
end
end ColdStartV13.VisitGeneralEasySourcePrice
#print axioms ColdStartV13.VisitGeneralEasySourcePrice.density_easy
