import ColdStartV13.VisitHardActualSource
import ColdStartV13.VisitHardRectangularForm

namespace ColdStartV13.VisitHardWindowForm
open MeasureTheory ProbabilityTheory Set Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitHardJointCorrection ColdStartV13.VisitHardRawDivergence
open ColdStartV13.VisitProjectedHardWindow ColdStartV13.VisitHardPolynomialInputs
open ColdStartV13.VisitHardSignedPosition ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitHardSourceWindow ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open scoped MeasureTheory ProbabilityTheory Gradient RealInnerProductSpace Topology
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

open ColdStartV13.VisitHardClosedIdentity ColdStartV13.VisitHardActualLowerLaw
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


open ColdStartV13.VisitHardRectangularForm ColdStartV13.VisitHardActualSource
open ColdStartV13.VisitHardFibreGrowth ColdStartV13.VisitHardSourceGrowth
open ColdStartV13.OUGradientBudget (observedPair)
open ColdStartV13.VisitInterpolatedMomentumPotential

theorem physical_window_rectangular (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A J : X→ℝ) (hA : Measurable A) (hJ : Measurable J)
    (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hHi : ∀x, κ x = retainedLaw (K₀ x) (absoluteGain c v))
    {b C : ℝ} (hb : 0<b) (hC : 0≤C) :
    let β := absoluteGain c v
    let U := relativeJointLog K₀ A β
    let G := fun p => Function.uncurry (relativeJointLog K₀ A (exp (-ouPrecisionClock c v p)*β))
    (∀ᵐ z ∂(volume : Measure X).prod volume,
      exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)) ≤ C*exp (-b*‖z‖^2)) →
    Measurable (Function.uncurry U) →
    (∀p∈Icc a (a+1), ContDiff ℝ 2 (G p) ∧ ContDiff ℝ 2 (momScore (G p)) ∧ Poly (fderiv ℝ (momScore (G p)))) →
    ∀ᵐ x ∂ν, ∀ p∈Icc a (a+1),
      let Q := fun o => momentumBlock (momScore (G p)) (x,o)
      (∀ o y, -(2*v)*‖y‖^2 ≤ ⟪y,Q o y⟫_ℝ) ∧
      ∀ R : K→X→X, (∀j,ContDiff ℝ 2 (R j)) → (∀j,C1Poly (R j)) → RectForm (physicalMomentumLaw (K₀ x) c p) Q R := by
  intro β U G hTail hU hw
  have hgap : a+1<v := by linarith [hv.1]
  have hβ : β^2<1 := by
    have hvpos : 0<v := by linarith [hv.1]
    have hn := (by positivity : 0<1/(2*v)).trans_le (physical_noise_lower hc hc' (by linarith [hv.1]:10≤v))
    change 0<1-(absoluteGain c v)^2 at hn
    linarith
  let q := fun z : S => ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)))
  have hμ := upper_joint_density ν κ K₀ A J hA hJ hν β hβ hU hHi
  have hqt : ∀ᵐ z ∂(volume : Measure X).prod volume, q z≤ENNReal.ofReal (C*exp (-b*‖z‖^2)) :=
    hTail.mono fun _ hz => ENNReal.ofReal_le_ofReal hz
  have hm : HasMoment (ν ⊗ₘ κ) := hμ ▸ VisitAdjointDensityMoment.pair_density_exponential_moment hb hC q hqt
  have hf (x : X) := (hHi x).trans (physical_law_is_absolute_observation (K₀ x) c v).symm
  filter_upwards [observed_fibre_moments ν κ hm] with x hx
  intro p hp Q
  have ht : HasMoment (physicalMomentumLaw (K₀ x) c p) := by
    rw [physical_observed_family K₀ κ hc hc' ha hgap hf p hp x]
    exact hx _
  have hpp := ha.trans hp.1
  have hpv := hp.2.trans hgap.le
  obtain ⟨hL,hW,hwp⟩ := hw p hp
  obtain ⟨sc⟩ := physical_gibbs_section K₀ A hc hc' hpp hpv x hL
  refine ⟨fun o y => ?_,fun R hR hRP =>
    (actual_rectangular_form _ ht p (G p) x hW hwp R hR hRP ⟨sc⟩).2⟩
  have hlo : -(2*p)*‖y‖^2 ≤ ⟪y,Q o y⟫_ℝ := by
    rw [show Q o = _ from sc.q o]; exact (sc.lower o y).trans_eq (q_uses_actual_hessian sc.W sc.smooth o y).symm
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hlo

theorem interpolated_window_rectangular (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A J : X→ℝ) (hA : Measurable A) (hJ : Measurable J)
    (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {a k h v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (hWin : h*(v+2)≤3/2)
    (hHi : ∀x, κ x = retainedLaw ((normalizedKernel K₀ k h) x) (scaledGain k h v))
    {b C : ℝ} (hb : 0<b) (hC : 0≤C) :
    let β := scaledGain k h v
    let U := relativeJointLog (normalizedKernel K₀ k h) A β
    let G := fun p => Function.uncurry (relativeJointLog (normalizedKernel K₀ k h) A (exp (-ouPrecisionClock 0 v p)*β))
    (∀ᵐ z ∂(volume : Measure X).prod volume,
      exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)) ≤ C*exp (-b*‖z‖^2)) →
    Measurable (Function.uncurry U) →
    (∀p∈Icc a (a+1), ContDiff ℝ 2 (G p) ∧ ContDiff ℝ 2 (momScore (G p)) ∧ Poly (fderiv ℝ (momScore (G p)))) →
    ∀ᵐ x ∂ν, ∀ p∈Icc a (a+1),
      let Q := fun o => momentumBlock (momScore (G p)) (x,o)
      (∀ o y, -(2*v)*‖y‖^2 ≤ ⟪y,Q o y⟫_ℝ) ∧
      ∀ R : K→X→X, (∀j,ContDiff ℝ 2 (R j)) → (∀j,C1Poly (R j)) → RectForm (interpolatedLaw (K₀ x) k h p) Q R := by
  intro β U G hTail hU hw
  have hgap : a+1<v := by linarith [hv.1]
  have hβ : β^2<1 := by
    have hn : 0<1-(scaledGain k h v)^2 := scaled_noise_positive hk hk' hh hh' (by linarith [hv.1]) hWin
    linarith
  let q := fun z : S => ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)))
  have hμ := upper_joint_density ν κ (normalizedKernel K₀ k h) A J hA hJ hν β hβ hU hHi
  have hqt : ∀ᵐ z ∂(volume : Measure X).prod volume, q z≤ENNReal.ofReal (C*exp (-b*‖z‖^2)) :=
    hTail.mono fun _ hz => ENNReal.ofReal_le_ofReal hz
  have hm : HasMoment (ν ⊗ₘ κ) := hμ ▸ VisitAdjointDensityMoment.pair_density_exponential_moment hb hC q hqt
  have hf (x : X) : κ x=interpolatedLaw (K₀ x) k h v := by
    rw [hHi,normalizedKernel_apply]
    exact (interpolated_law_eq_gainLaw (K₀ x) hk (by linarith [hv.1]:10≤v)).symm
  filter_upwards [observed_fibre_moments ν κ hm] with x hx
  intro p hp Q
  have ht : HasMoment (interpolatedLaw (K₀ x) k h p) := by
    rw [interpolated_observed_family K₀ κ hk hk' hh hh' ha hgap hWin hf p hp x]
    exact hx _
  have hpp := ha.trans hp.1
  have hpv := hp.2.trans hgap.le
  obtain ⟨hL,hW,hwp⟩ := hw p hp
  obtain ⟨sc⟩ := interpolated_gibbs_section K₀ A hk hk' hh hh' hpp hpv hWin x hL
  refine ⟨fun o y => ?_,fun R hR hRP =>
    (actual_rectangular_form _ ht p (G p) x hW hwp R hR hRP ⟨sc⟩).2⟩
  have hlo : -(2*p)*‖y‖^2 ≤ ⟪y,Q o y⟫_ℝ := by
    rw [show Q o = _ from sc.q o]; exact (sc.lower o y).trans_eq (q_uses_actual_hessian sc.W sc.smooth o y).symm
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hlo

end
end ColdStartV13.VisitHardWindowForm
#print axioms ColdStartV13.VisitHardWindowForm.physical_window_rectangular
#print axioms ColdStartV13.VisitHardWindowForm.interpolated_window_rectangular
