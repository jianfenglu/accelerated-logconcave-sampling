import ColdStartV13.VisitActualMixedBudget
import ColdStartV13.VisitGeneralSideHardBudget
import ColdStartV13.VisitGeneralEasySourcePrice
import ColdStartV13.VisitGeneralMixedJoin
import ColdStartV13.VisitGeneralSideNormalize
namespace ColdStartV13.VisitGeneralSideObservation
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
theorem one_observation (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {gain dg : ℝ→ℝ} {a v σ η : ℝ} (Wg : VisitGeneralGainMatrix.Chart gain dg a v σ η) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hHi : ∀x, κhi x=retainedLaw (κ x) (gain v))
    (J A : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 2 N) (hNop : ∀x,‖N x‖≤1)
    (hZ : Integrable (fun x => exp (-J x)) volume) (hJP : C1Poly J) (hNP : C1Poly N)

    (ψ : S → V K) (φ : ℝ→S→V K) (hφ : VisitGeneralActualEasyRead.ProjectedMark ν κhi a (time gain v) ψ φ)
    (hφM : Measurable (Function.uncurry φ))
    (hφJ : Measurable (fun s : ℝ×S => jac (fun o=>φ s.1 (s.2.1,o)) s.2.2)) (hφD : Measurable (fun q : ℝ×S => fderiv ℝ (φ q.1) q.2))
    (m : ℕ) {Dφ : ℝ} (hDφ : 0≤Dφ) (hφG : ∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (φ p) z‖≤Dφ*(1+‖z‖)^m) 
    (hA : Measurable A) (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {C L b C₀ Z : ℝ} (hZ₄ : 0≤Z) (hb : 0<b) (hC₀ : 0≤C₀) (hC : 0≤C) (hL : 1≤L)
    (hd : 0<dimension I) (hdl : log (dimension I)≤L) (hvl : v≤100*L+13)
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ J) x‖ ≤ D*(1+‖x‖)^n)
    (hDN : ∀ x, ‖fderiv ℝ N x‖ ≤ D*(1+‖x‖)^n) :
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
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 3 (w p)) →
    Measurable (fun q : ℝ×S => w q.1 q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2) →
    (∀ p ∈ Icc a (a+1), ∀ z : S, ‖w p z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w p))) z‖≤D*(1+‖z‖)^n) →
    (∀p∈Icc a (a+1), Primitive (G p) (φ p)) →
    Measurable (fun s : ℝ×S => posScore (G s.1) s.2) →
    Measurable (fun s : ℝ×S => jac (fun o => posScore (G s.1) (s.2.1,o)) s.2.2) →
    WindowJets J G a →
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let E := fun p => ∫z, hard G N φ p z + easy G N φ p z ∂retainedLower μ (t p)
    Integrable E ζ ∧ (∫p, |E p| ∂ζ) ≤ (2*VisitGeneralMixedNormalize.price C L σ η)*
      √(∫ z,‖ψ z‖^2 ∂μ)*√((∫z,‖f z‖^2 ∂μ)+(∫z,‖wh z‖^2 ∂μ)+((2:ℝ)^(-4*L)*(1+Z/(2:ℝ)^(L*C)))) := by
  intro β μ t U G M f wh w hTail h4 hU hScore hG hW h0 h1 h2 h3 hWG hP hg hj j ζ E
  have hvv : v∈Icc a v := ⟨by linarith [hv.1],le_rfl⟩
  have hβ : β^2<1 := by have hh := (Wg.bounds hvv).1; change (gain v)^2<1; linarith
  have hβ₀ : 0<β := Wg.positive _ hvv
  have htM : Measurable t := measurable_const.sub (Real.measurable_log.comp Wg.measurable)
  have htP (p : ℝ) (hp : p∈Icc a (a+1)) := (attenuation Wg.toWindow hp).1.le
  let q := fun z : S => ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)))
  have hμ := upper_joint_density ν κhi κ A J hA hJ.continuous.measurable hν β hβ hU.continuous.measurable hHi
  have hqt := hTail.mono fun _ hz => ENNReal.ofReal_le_ofReal hz
  have hMom : ExponentialSquareMoment.HasMoment μ := by
    dsimp only [μ]
    rw [hμ]
    exact VisitAdjointDensityMoment.pair_density_exponential_moment hb hC₀ q hqt
  have hφc (p : ℝ) (hp : p∈Icc a (a+1)) : Differentiable ℝ (φ p) := (hP p hp).fC.differentiable (by decide)
  have nc x i : ‖fderiv ℝ N x (std i)‖ ≤ D*(1+‖x‖)^n := by
    have hx := (fderiv ℝ N x).le_opNorm (std i)
    rw [(std (I:=I)).orthonormal.norm_eq_one i,mul_one] at hx
    exact hx.trans (hDN x)
  have hh := VisitGeneralSideHardBudget.absolute_budget ν κ κhi Wg ha hv hHi J A hJ hPSD N hN hNop hZ hJP hNP ψ φ hφ hφM hφJ hφD m hDφ hφG
    hA hν hZ₄ hb hC₀ hC hL hd hdl hvl n hD hH hDN hTail h4 hU hScore hG hW h0 h1 h2 h3 hWG hP hg hj j
  have he := VisitGeneralEasySourcePrice.density_easy ν κ κhi Wg hβ₀ hβ hHi J A hJ hPSD N (hN.of_le (by decide))
    hNop ψ φ hφ hφD hφc q hμ hb hC₀ hqt n hD hH nc (fun _ => rfl) hU hScore hG h0 h1
  have zz := VisitGeneralMixedJoin.mixed_join μ hMom t htM htP G N (hN.of_le (by decide)) hNop φ n m hD hDφ hDN hφc hφD hφG _ _
    (fun p hp => (hW p hp).differentiable (by decide)) h0 h1 (fun p hp z => ⟨(hWG p hp z).1,(hWG p hp z).2.1⟩)
    hh.2 he
  let P := ∫z,‖ψ z‖^2 ∂μ
  let U₀ := ∫z,‖f z‖^2 ∂μ
  let W₀ := ∫z,‖wh z‖^2 ∂μ
  let a₀ := v^2/(2*σ)
  let D₀ := (1+2*σ)*v^2/σ
  let R₀ := 10+v/(2*η)
  let M₀ := VisitGeneralSelectedBudget.cap L σ η
  let B₀ := (threshold (C+8) (L+M₀) M₀)^2+2
  let ε := ((2:ℝ)^(-4*L)*(1+Z/(2:ℝ)^(L*C)))
  let Y₀ := (√a₀*√U₀+√W₀)*(√a₀*√P)
  let X₀ := √P*√(100*(D₀*(W₀+a₀*U₀)+B₀*U₀+8*ε))+(1+4*R₀+a₀)*√P*√U₀
  have eq₁ : v^2/σ/2=a₀ := by dsimp [a₀]; ring
  have eq₂ : VisitGeneralHPrice.besselFactor v σ=D₀ := by dsimp [VisitGeneralHPrice.besselFactor,D₀]; ring
  have hu₀ : 0≤U₀ := integral_nonneg fun _=>sq_nonneg _
  have hw₀ : 0≤W₀ := integral_nonneg fun _=>sq_nonneg _
  have hsum : (∫p, |E p| ∂ζ)≤2*X₀+Y₀ := by
    dsimp only at zz
    rw [eq₁,eq₂] at zz
    have h₂ : (∫p,|E p| ∂ζ) ≤ 2*(√P*√(100*(D₀*(W₀+a₀*U₀)+(B₀*U₀+8*ε))) +
        (1+4*R₀+a₀)*√P*√U₀) + Y₀ := zz.2
    simpa only [X₀,add_assoc] using h₂
  have hnorm : X₀+Y₀ ≤ VisitGeneralMixedNormalize.price C L σ η*√P*√(U₀+W₀+ε) :=
    VisitGeneralSideNormalize.normalize_side (P:=P) (by dsimp only [ε]; positivity) hL Wg.rate Wg.positiveNoise (by linarith [hv.1]) hvl hu₀ hw₀
  have hpos : 0≤Y₀ := by dsimp only [Y₀]; positivity
  refine ⟨zz.1,hsum.trans ?_⟩
  change 2*X₀+Y₀ ≤ 2*VisitGeneralMixedNormalize.price C L σ η*√P*√(U₀+W₀+ε)
  linarith only [hnorm,hpos]
end
end ColdStartV13.VisitGeneralSideObservation
#print axioms ColdStartV13.VisitGeneralSideObservation.one_observation
