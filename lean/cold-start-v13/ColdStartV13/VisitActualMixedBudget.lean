import ColdStartV13.VisitEasySourcePrice
import ColdStartV13.VisitActualMixedJoin


namespace ColdStartV13.VisitActualMixedBudget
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
theorem physical_mixed_budget (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hHi : ∀x, κhi x=retainedLaw (κ x) (absoluteGain c v))
    (J A : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 2 N) (hNop : ∀x,‖N x‖≤1)
    (hZ : Integrable (fun x => exp (-J x)) volume) (hJP : C1Poly J) (hNP : C1Poly N)

    (ψ : S → V K) (φ : ℝ→S→V K) (hφ : ProjectedMark ν κhi c a v ψ φ)
    (hφM : Measurable (Function.uncurry φ)) (hφD : Measurable (fun q : ℝ×S => fderiv ℝ (φ q.1) q.2))
    (m : ℕ) {Dφ : ℝ} (hDφ : 0≤Dφ) (hφG : ∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (φ p) z‖≤Dφ*(1+‖z‖)^m) 
    (hA : Measurable A) (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {C L b C₀ : ℝ} (hb : 0<b) (hC₀ : 0≤C₀) (hC : 0≤C) (hL : 1≤L)
    (hd : 0<dimension I) (hdl : log (dimension I)≤L) (hvl : log v≤L)
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ J) x‖ ≤ D*(1+‖x‖)^n)
    (hDN : ∀ x, ‖fderiv ℝ N x‖ ≤ D*(1+‖x‖)^n) :
    let β := absoluteGain c v
    let μ := ν ⊗ₘ κhi
    let t := ouPrecisionClock c v
    let U := relativeJointLog κ A β
    let G := fun p => Function.uncurry (relativeJointLog κ A (Real.exp (-t p)*β))
    let M := hNRoot J hJ N
    let f := fun z : S => upperPositionScore U z.1 z.2
    let wh := fun z : S => weightedScore (κ z.1) (M z.1) β z.2
    let w := fun p => momScore (G p)
    (∀ᵐ z ∂(volume : Measure X).prod volume, exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)) ≤ C₀*exp (-b*‖z‖^2)) →
    (∫⁻ z, ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ) ≤ ENNReal.ofReal ((2:ℝ)^(L*C)) →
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
    Integrable E ζ ∧ (∫p, |E p| ∂ζ) ≤ 2*(√(∫ z, ‖ψ z‖^2 ∂μ)*
      √(100*((4*v^2)*((∫ z, ‖wh z‖^2 ∂μ)+4*v^2*(∫ z, ‖f z‖^2 ∂μ))+(((threshold (C+8) L v)^2+2)*(∫ z, ‖f z‖^2 ∂μ)+8*(2:ℝ)^(-4*L)))) +
      (1+4*v+4*v^2)*√(∫ z, ‖ψ z‖^2 ∂μ)*√(∫ z, ‖f z‖^2 ∂μ)) +
      (2*v*√(∫z, ‖f z‖^2 ∂μ)+√(∫z, ‖wh z‖^2 ∂μ))*(2*v*√(∫z, ‖ψ z‖^2 ∂μ)) := by
  intro β μ t U G M f wh w hTail h4 hU hScore hG hW h0 h1 h2 h3 hWG hP hg hj j ζ E
  have hvp : 10≤v := by linarith [hv.1]
  have hβ₀ : 0<β := physical_gain_positive hc₀ hc₁ hvp
  have hβ : β^2<1 := by
    have hvpos : 0<v := by linarith
    have hn := (by positivity : 0<1/(2*v)).trans_le (physical_noise_lower hc₀ hc₁ hvp)
    change 0<1-(absoluteGain c v)^2 at hn
    linarith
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
  have hh := physical_absolute_budget ν κ κhi hc₀ hc₁ ha hv hHi J A hJ hPSD N hN hNop hZ hJP hNP ψ φ hφ hφM hφD m hDφ hφG
    hA hν hb hC₀ hC hL hd hdl hvl n hD hH hDN hTail h4 hU hScore hG hW h0 h1 h2 h3 hWG hP hg hj j
  have he := physical_density_easy ν κ κhi hc₀ hc₁ ha hv hβ₀ hβ hHi J A hJ hPSD N (hN.of_le (by decide))
    hNop ψ φ hφ hφD hφc q hμ hb hC₀ hqt n hD hH nc (fun _ => rfl) hU hScore hG hg hj h0 h1
  exact mixed_join μ hMom hc₀ hc₁ ha hv G N (hN.of_le (by decide)) hNop φ n m hD hDφ hDN hφc hφD hφG _ _
    (fun p hp => (hW p hp).differentiable (by decide)) h0 h1 (fun p hp z => ⟨(hWG p hp z).1,(hWG p hp z).2.1⟩)
    hh.2 he

theorem interpolated_mixed_budget (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {a k h v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (hWin : h*(v+2)≤3/2)
    (hHi : ∀x,κhi x=retainedLaw (normalizedKernel κ k h x) (scaledGain k h v))
    (J A : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 2 N) (hNop : ∀x,‖N x‖≤1)
    (hZ : Integrable (fun x => exp (-J x)) volume) (hJP : C1Poly J) (hNP : C1Poly N)

    (ψ : S → V K) (φ : ℝ→S→V K) (hφ : ProjectedMark ν κhi 0 a v ψ φ)
    (hφM : Measurable (Function.uncurry φ)) (hφD : Measurable (fun q : ℝ×S => fderiv ℝ (φ q.1) q.2))
    (m : ℕ) {Dφ : ℝ} (hDφ : 0≤Dφ) (hφG : ∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (φ p) z‖≤Dφ*(1+‖z‖)^m) 
    (hA : Measurable A) (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {C L b C₀ : ℝ} (hb : 0<b) (hC₀ : 0≤C₀) (hC : 0≤C) (hL : 1≤L)
    (hd : 0<dimension I) (hdl : log (dimension I)≤L) (hvl : log v≤L)
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ J) x‖ ≤ D*(1+‖x‖)^n)
    (hDN : ∀ x, ‖fderiv ℝ N x‖ ≤ D*(1+‖x‖)^n) :
    let β := scaledGain k h v
    let μ := ν ⊗ₘ κhi
    let t := ouPrecisionClock 0 v
    let U := relativeJointLog (normalizedKernel κ k h) A β
    let G := fun p => Function.uncurry (relativeJointLog (normalizedKernel κ k h) A (Real.exp (-t p)*β))
    let M := hNRoot J hJ N
    let f := fun z : S => upperPositionScore U z.1 z.2
    let wh := fun z : S => weightedScore ((normalizedKernel κ k h) z.1) (M z.1) β z.2
    let w := fun p => momScore (G p)
    (∀ᵐ z ∂(volume : Measure X).prod volume, exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)) ≤ C₀*exp (-b*‖z‖^2)) →
    (∫⁻ z, ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ) ≤ ENNReal.ofReal ((2:ℝ)^(L*C)) →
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
    Integrable E ζ ∧ (∫p, |E p| ∂ζ) ≤ 2*(√(∫ z, ‖ψ z‖^2 ∂μ)*
      √(100*((4*v^2)*((∫ z, ‖wh z‖^2 ∂μ)+4*v^2*(∫ z, ‖f z‖^2 ∂μ))+(((threshold (C+8) L v)^2+2)*(∫ z, ‖f z‖^2 ∂μ)+8*(2:ℝ)^(-4*L)))) +
      (1+4*v+4*v^2)*√(∫ z, ‖ψ z‖^2 ∂μ)*√(∫ z, ‖f z‖^2 ∂μ)) +
      (2*v*√(∫z, ‖f z‖^2 ∂μ)+√(∫z, ‖wh z‖^2 ∂μ))*(2*v*√(∫z, ‖ψ z‖^2 ∂μ)) := by
  intro β μ t U G M f wh w hTail h4 hU hScore hG hW h0 h1 h2 h3 hWG hP hg hj j ζ E
  have hvp : 10≤v := by linarith [hv.1]
  have hβ₀ : 0<β := (scaled_gain_bounds hk hk' hh hh' hvp hWin).1
  have hβ : β^2<1 := by
    have hn : 0<1-(scaledGain k h v)^2 := scaled_noise_positive hk hk' hh hh' hvp hWin
    linarith
  let q := fun z : S => ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)))
  have hμ := upper_joint_density ν κhi (normalizedKernel κ k h) A J hA hJ.continuous.measurable hν β hβ hU.continuous.measurable hHi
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
  have hh := interpolated_absolute_budget ν κ κhi hk hk' hh hh' ha hv hWin hHi J A hJ hPSD N hN hNop hZ hJP hNP ψ φ hφ hφM hφD m hDφ hφG
    hA hν hb hC₀ hC hL hd hdl hvl n hD hH hDN hTail h4 hU hScore hG hW h0 h1 h2 h3 hWG hP hg hj j
  have he := physical_density_easy ν (normalizedKernel κ k h) κhi (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1/128) ha hv hβ₀ hβ hHi J A hJ hPSD N (hN.of_le (by decide))
    hNop ψ φ hφ hφD hφc q hμ hb hC₀ hqt n hD hH nc (fun _ => rfl) hU hScore hG hg hj h0 h1
  exact mixed_join μ hMom (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1/128) ha hv G N (hN.of_le (by decide)) hNop φ n m hD hDφ hDN hφc hφD hφG _ _
    (fun p hp => (hW p hp).differentiable (by decide)) h0 h1 (fun p hp z => ⟨(hWG p hp z).1,(hWG p hp z).2.1⟩)
    hh.2 he

end
end ColdStartV13.VisitActualMixedBudget
#print axioms ColdStartV13.VisitActualMixedBudget.physical_mixed_budget
#print axioms ColdStartV13.VisitActualMixedBudget.interpolated_mixed_budget

