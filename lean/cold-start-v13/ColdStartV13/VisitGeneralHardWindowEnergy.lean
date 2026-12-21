import ColdStartV13.VisitHardWindowEnergy
import ColdStartV13.VisitGeneralActualWindowAdjoint
import ColdStartV13.VisitGeneralHField
namespace ColdStartV13.VisitGeneralHardWindowEnergy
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
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitGaussianAbsoluteDensityIntegrable (integrable_gaussian_absolute_density)

theorem actual_window_energy (μ : Measure S) [IsFiniteMeasure μ]
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (hPSD : ∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    (hZ : Integrable (fun x => exp (-J x)) volume)
    (U : X→X→ℝ) (hU : ContDiff ℝ 2 (Function.uncurry U))
    (N : X→V K→L[ℝ]X) (hN : ContDiff ℝ 2 N) (hNop : ∀x, ‖N x‖≤1)
    (G : ℝ→S→ℝ) {a : ℝ} (t : ℝ→ℝ) (ht : Measurable t) (ht₀ : ∀p∈Icc a (a+1),0≤t p) (χ : ℝ→ℝ) (hχ : ∀p,0≤χ p ∧ χ p≤1)
    (hG : ∀p∈Icc a (a+1), ContDiff ℝ 2 (G p))
    {b C₀ : ℝ} (hb : 0<b) (hC₀ : 0≤C₀)
    (hTail : ∀ᵐ z ∂(volume : Measure X).prod volume,
      exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)) ≤ C₀*exp (-b*‖z‖^2))
    (hμ : μ = ((volume : Measure X).prod volume).withDensity 
      (fun z => ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)))))
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (hH : ∀x, ‖fderiv ℝ (fderiv ℝ J) x‖ ≤ D*(1+‖x‖)^n)
    (hDN : ∀x, ‖fderiv ℝ N x‖ ≤ D*(1+‖x‖)^n)
    (hScore : ∀z, ‖fderiv ℝ (Function.uncurry U) z‖ ≤ D*(1+‖z‖)^n) :
    let w := fun p => momScore (G p)
    let M := hNRoot J hJ N
    let T := fun o => VisitGeneralSelectedScore.chosen w t a χ o
    let H := fun z : S => hsSq (std (I:=I)) ((M z.1).comp (T z.2 z.1)) + VisitGeneralHField.jet w t a χ z.1 z.2
    let B := fun z : S => scoreCost (gradient (fun x => U x z.2)) (T z.2) z.1
    let Δ := fun z : S => localDiv (std (I:=I)) (gradient J) (sourceR N (T z.2)) z.1
    (∀p∈Icc a (a+1), ContDiff ℝ 3 (w p)) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2) →
    (∀p∈Icc a (a+1), ∀z:S, ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w p))) z‖≤D*(1+‖z‖)^n) →
    AEStronglyMeasurable Δ μ ∧ Integrable (fun z => ‖Δ z‖^2) μ ∧ Integrable H μ ∧
      (∫ z, ‖Δ z‖^2 ∂μ) ≤ 100*(∫ z, H z+B z ∂μ) := by
  intro w M T H B Δ hw h1 h2 h3 hg
  let q := fun z : S => ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)))
  have hq : Measurable q := by
    apply Measurable.ennreal_ofReal
    exact ((Real.continuous_exp.comp (hJ.continuous.comp continuous_fst).neg).mul
      ((show Continuous (fun z : S => stdDensity z.2) by unfold stdDensity; fun_prop).mul
        (Real.continuous_exp.comp hU.continuous))).measurable
  have hden (x o : X) : q (x,o)=ENNReal.ofReal (stdDensity o*exp (-(J x-U x o))) := by
    unfold q
    rw [show -(J x-U x o)=-J x+U x o by ring,exp_add]
    congr 1; ring
  have hqt := hTail.mono fun _ hz => ENNReal.ofReal_le_ofReal hz
  let P := siteGradient (VisitRelativeScoreSlots.left (M:=X) (P:=X))
  let f := fun z : S => gradient (fun x => U x z.2) z.1
  have he (z : S) : f z = posScore (Function.uncurry U) z :=
    (posScore_eq_gradient _ z (hU.differentiable (by decide) z)).symm
  have hm : StronglyMeasurable f := by
    rw [show f = posScore (Function.uncurry U) from funext he]
    exact (posScore_smooth _ hU).continuous.stronglyMeasurable
  let C := 1+D+‖P‖*D
  have hc : 1≤C := by dsimp [C]; linarith [mul_nonneg (norm_nonneg P) hD]
  have hdc : D≤C := by dsimp [C]; linarith [mul_nonneg (norm_nonneg P) hD]
  have inc (z : ℝ) (hz : 0≤z) := mul_le_mul_of_nonneg_right hdc (pow_nonneg (by linarith : 0≤1+z) n)
  have hF (z : S) : ‖f z‖ ≤ C*(1+‖z‖)^n := by
    rw [he]
    exact (P.le_opNorm _).trans (((mul_le_mul_of_nonneg_left (hScore z) (norm_nonneg P)).trans_eq
      (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : ‖P‖*D≤C) (by positivity)))
  have hL (o : X) : ContDiff ℝ 2 (fun x => U x o) := hU.comp (contDiff_id.prodMk contDiff_const)
  have : IsFiniteMeasure (((volume : Measure X).prod volume).withDensity q) := by rw [←hμ]; infer_instance
  obtain ⟨hΔ,hHI,hΔI,hΔE⟩ := VisitGeneralActualWindowAdjoint.general_window_adjoint
    hJ hPSD hZ (fun o x => U x o) hL (VisitHardWindowEnergy.tilted_position_sections J hJ.continuous U hU.continuous hb hC₀ hTail)
    N hN hNop G a t ht ht₀ χ (fun p => (hχ p).2) hG q hq stdDensity
    (fun o => by unfold stdDensity; positivity) hden hb hC₀ hqt n hc (fun x => (hH x).trans (inc _ (norm_nonneg _)))
    (fun x => (hDN x).trans (inc _ (norm_nonneg _))) hm hF hw h1.stronglyMeasurable h2.stronglyMeasurable
    h3.stronglyMeasurable (fun p hp z => ⟨(hg p hp z).1.trans (inc _ (norm_nonneg _)),
      (hg p hp z).2.1.trans (inc _ (norm_nonneg _)),(hg p hp z).2.2.trans (inc _ (norm_nonneg _))⟩)
  rw [hμ]
  exact ⟨hΔ.aestronglyMeasurable,hΔI,hHI,hΔE⟩
end
end ColdStartV13.VisitGeneralHardWindowEnergy
#print axioms ColdStartV13.VisitGeneralHardWindowEnergy.actual_window_energy
