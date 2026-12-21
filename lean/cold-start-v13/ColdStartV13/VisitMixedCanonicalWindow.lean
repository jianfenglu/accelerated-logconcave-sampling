import ColdStartV13.VisitManuscriptOneObservation


namespace ColdStartV13.VisitMixedCanonicalWindow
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
open ColdStartV13.VisitHardWindowEnergy ColdStartV13.VisitHardPricedEndpoint
open ColdStartV13.VisitHardClosedIdentity ColdStartV13.VisitHardSourceWindow
open ColdStartV13.VisitHardPolynomialInputs
open ColdStartV13.VisitHardJointCorrection ColdStartV13.VisitHardSourceGrowth
open ColdStartV13.VisitHardCorrectionWindow (jac)
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitHardSignedBudget ColdStartV13.VisitHardActualAbsolute
open ColdStartV13.VisitHardAbsoluteBudget ColdStartV13.VisitActualEasyRead
open ColdStartV13.VisitEasySourcePrice ColdStartV13.VisitActualMixedJoin
variable [DecidableEq K]
open ColdStartV13.VisitActualMixedBudget ColdStartV13.VisitMixedPrecisionPolynomial
open ColdStartV13.VisitHardSignedPosition (lowerLaw)
open ColdStartV13.VisitHardActualLowerLaw (refLog physical_lower_reference interpolated_lower_reference)
open ColdStartV13.VisitSelectedMomentumQ (physical_clock_lower_gain)
def canonicalLog (κ : Kernel X X) (A : X→ℝ) (g : ℝ→ℝ) (p : ℝ) :=
  Function.uncurry (relativeJointLog κ A (g p))
def literal (J : X→ℝ) (G : ℝ→S→ℝ) (N : X→V K→L[ℝ]X) (φ : ℝ→S→V K) (p : ℝ) :=
  ∫z, hard G N φ p z+easy G N φ p z ∂lowerLaw J refLog (G p)
omit [DecidableEq I] [DecidableEq K] in
theorem physical_common_integral (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {c a v p : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : a+1<v) (hp : p∈Icc a (a+1))
    (hHi : ∀x,κhi x=retainedLaw (κ x) (absoluteGain c v))
    (A J : X→ℝ) (hA : Measurable A) (hJ : Measurable J)
    (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    (N : X→V K→L[ℝ]X) (φ : ℝ→S→V K) :
    let t := ouPrecisionClock c v
    let B := canonicalLog κ A (absoluteGain c)
    let G := fun r => Function.uncurry (relativeJointLog κ A (exp (-t r)*absoluteGain c v))
    Measurable (G p) → (∫z, hard G N φ p z+easy G N φ p z ∂retainedLower (ν ⊗ₘ κhi) (t p))=literal J B N φ p := by
  intro t B G hG
  have eq := physical_lower_reference ν κ κhi A J hA hJ hν hc hc' ha hv hHi p hp hG
  have eg : G p=B p := by
    dsimp [G,B,t,canonicalLog]
    rw [physical_clock_lower_gain hc hc' (ha.trans hp.1) (hp.2.trans hv.le)]
  change retainedLower (ν ⊗ₘ κhi) (t p)=lowerLaw J refLog (G p) at eq
  simp only [literal,eq,hard,easy,eg]
omit [DecidableEq I] [DecidableEq K] in
theorem interpolated_common_integral (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {k h a v p : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : a+1<v) (hp : p∈Icc a (a+1)) (hWin : h*(v+2)≤3/2)
    (hHi : ∀x,κhi x=retainedLaw (normalizedKernel κ k h x) (scaledGain k h v))
    (A J : X→ℝ) (hA : Measurable A) (hJ : Measurable J)
    (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    (N : X→V K→L[ℝ]X) (φ : ℝ→S→V K) :
    let t := ouPrecisionClock 0 v
    let B := canonicalLog (normalizedKernel κ k h) A (scaledGain k h)
    let G := fun r => Function.uncurry (relativeJointLog (normalizedKernel κ k h) A (exp (-t r)*scaledGain k h v))
    Measurable (G p) → (∫z, hard G N φ p z+easy G N φ p z ∂retainedLower (ν ⊗ₘ κhi) (t p))=literal J B N φ p := by
  intro t B G hG
  have eq := interpolated_lower_reference ν κ κhi A J hA hJ hν hk hk' hh hh' ha hv hWin hHi p hp hG
  have hp₀ := ha.trans hp.1
  have hpv := hp.2.trans hv.le
  have hw : h*(p+2)≤3/2 := (mul_le_mul_of_nonneg_left (by linarith) hh).trans hWin
  have hvg := (scaled_gain_bounds hk hk' hh hh' (hp₀.trans hpv) hWin).1
  have hpg := (scaled_gain_bounds hk hk' hh hh' hp₀ hw).1
  have eg : G p=B p := by
    dsimp [G,B,t,canonicalLog]
    rw [←scaled_clock_eq hk hp₀ (hp₀.trans hpv),neg_sub,exp_sub,exp_log hpg,exp_log hvg,div_mul_cancel₀ _ hvg.ne']
  change retainedLower (ν ⊗ₘ κhi) (t p)=lowerLaw J refLog (G p) at eq
  simp only [literal,eq,hard,easy,eg]
end
end ColdStartV13.VisitMixedCanonicalWindow
#print axioms ColdStartV13.VisitMixedCanonicalWindow.physical_common_integral
#print axioms ColdStartV13.VisitMixedCanonicalWindow.interpolated_common_integral
