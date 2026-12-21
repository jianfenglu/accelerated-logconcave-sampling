import ColdStartV13.VisitActualMixedBudget
import ColdStartV13.VisitGeneralOneObservation
import ColdStartV13.VisitGeneralEasySourcePrice
import ColdStartV13.VisitGeneralMixedJoin
import ColdStartV13.VisitGeneralSideNormalize
namespace ColdStartV13.VisitGeneralSideFrame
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

open ColdStartV13.VisitGeneralGainClock
set_option maxHeartbeats 1000000
/-- The literal conditional problem attached to one side value; no proof
of either a conditional fourth cutoff or a final price belongs to it. -/
structure Frame (I K : Type*) [Fintype I] [Fintype K] where
  ν : Measure (V I)
  κ : Kernel (V I) (V I)
  Hi : Kernel (V I) (V I)
  prob : IsProbabilityMeasure ν
  priorMark : IsMarkovKernel κ
  highMark : IsMarkovKernel Hi
  J : V I→ℝ
  A : V I→ℝ
  J2 : ContDiff ℝ 2 J
  N : V I→V K→L[ℝ]V I
  ψ : (V I×V I)→V K
  φ : ℝ→(V I×V I)→V K
  gain : ℝ→ℝ
  speed : ℝ→ℝ

namespace Frame
variable (d : Frame I K)
instance probInst : IsProbabilityMeasure d.ν := d.prob
instance priorInst : IsMarkovKernel d.κ := d.priorMark
instance highInst : IsMarkovKernel d.Hi := d.highMark
def μ := d.ν ⊗ₘ d.Hi
def upper (v : ℝ) := relativeJointLog d.κ d.A (d.gain v)
def lo (v p : ℝ) := Function.uncurry (relativeJointLog d.κ d.A (Real.exp (-time d.gain v p)*d.gain v))
def pos (v : ℝ) (z : S) := upperPositionScore (d.upper v) z.1 z.2
def weighted (v : ℝ) (z : S) := weightedScore (d.κ z.1) (hNRoot d.J d.J2 d.N z.1) (d.gain v) z.2
def F := ∫z,‖d.ψ z‖^2 ∂d.μ
def G (v : ℝ) := (∫z,‖d.pos v z‖^2 ∂d.μ)+(∫z,‖d.weighted v z‖^2 ∂d.μ)
def fourth (v : ℝ) : ℝ≥0∞ := ∫⁻z,ENNReal.ofReal (‖d.pos v z-gradient d.J z.1‖^4) ∂d.μ
def pay (v p : ℝ) (z : S) := hard (d.lo v) d.N d.φ p z + easy (d.lo v) d.N d.φ p z
def E (v p : ℝ) := ∫z,d.pay v p z ∂retainedLower d.μ (time d.gain v p)
end Frame

/-- Parameters and Gaussian-polynomial raw data only; importantly, no
bound on the conditional fourth moment, hard/easy output or selected
adjoint price is contained in this source record. -/
structure Regular (d : Frame I K) (a v σ η : ℝ) : Prop where
  chart : VisitGeneralGainMatrix.Chart d.gain d.speed a v σ η
  high : ∀x,d.Hi x=retainedLaw (d.κ x) (d.gain v)
  convex : ∀x z,0≤fderiv ℝ (fderiv ℝ d.J) x z z
  matrix : ContDiff ℝ 2 d.N
  contract : ∀x,‖d.N x‖≤1
  reference : Integrable (fun x=>exp (-d.J x)) volume
  polyJ : C1Poly d.J
  polyN : C1Poly d.N
  projected : VisitGeneralActualEasyRead.ProjectedMark d.ν d.Hi a (time d.gain v) d.ψ d.φ
  markMeas : Measurable (Function.uncurry d.φ)
  markJac : Measurable (fun s : ℝ×S=>jac (fun o=>d.φ s.1 (s.2.1,o)) s.2.2)
  markDer : Measurable (fun s : ℝ×S=>fderiv ℝ (d.φ s.1) s.2)
  markPoly : ∃ m : ℕ,∃ Dφ≥0,∀p∈Icc a (a+1),∀z,‖fderiv ℝ (d.φ p) z‖≤Dφ*(1+‖z‖)^m
  marginalMeas : Measurable d.A
  marginalLaw : d.ν=volume.withDensity (fun x=>ENNReal.ofReal (exp (d.A x-d.J x)))
  highTail : ∃b>0,∃C₀≥0,∀ᵐz∂(volume : Measure X).prod volume,
    exp (-d.J z.1)*(stdDensity z.2*exp (d.upper v z.1 z.2))≤C₀*exp (-b*‖z‖^2)
  upperSmooth : ContDiff ℝ 2 (Function.uncurry (d.upper v))
  lowSmooth : ∀p∈Icc a (a+1),ContDiff ℝ 2 (d.lo v p)
  momSmooth : ∀p∈Icc a (a+1),ContDiff ℝ 3 (momScore (d.lo v p))
  momMeas : Measurable (fun q : ℝ×S=>momScore (d.lo v q.1) q.2)
  momMeas₁ : Measurable (fun q : ℝ×S=>fderiv ℝ (momScore (d.lo v q.1)) q.2)
  momMeas₂ : Measurable (fun q : ℝ×S=>fderiv ℝ (fderiv ℝ (momScore (d.lo v q.1))) q.2)
  momMeas₃ : Measurable (fun q : ℝ×S=>fderiv ℝ (fderiv ℝ (fderiv ℝ (momScore (d.lo v q.1)))) q.2)
  polynomial : ∃n : ℕ,∃D≥0,
    (∀x,‖fderiv ℝ (fderiv ℝ d.J) x‖≤D*(1+‖x‖)^n) ∧
    (∀x,‖fderiv ℝ d.N x‖≤D*(1+‖x‖)^n) ∧
    (∀z,‖fderiv ℝ (Function.uncurry (d.upper v)) z‖≤D*(1+‖z‖)^n) ∧
    (∀p∈Icc a (a+1),∀z : S, let w := momScore (d.lo v p)
       ‖w z‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ w z‖≤D*(1+‖z‖)^n ∧
       ‖fderiv ℝ (fderiv ℝ w) z‖≤D*(1+‖z‖)^n ∧
       ‖fderiv ℝ (fderiv ℝ (fderiv ℝ w)) z‖≤D*(1+‖z‖)^n)
  prim : ∀p∈Icc a (a+1),Primitive (d.lo v p) (d.φ p)
  posMeas : Measurable (fun q : ℝ×S=>posScore (d.lo v q.1) q.2)
  posJac : Measurable (fun s : ℝ×S=>jac (fun o=>posScore (d.lo v s.1) (s.2.1,o)) s.2.2)
  windowJets : WindowJets d.J (d.lo v) a

end
end ColdStartV13.VisitGeneralSideFrame
