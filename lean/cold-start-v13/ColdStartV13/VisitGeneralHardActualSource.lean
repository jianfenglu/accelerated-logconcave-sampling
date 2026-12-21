import ColdStartV13.VisitHardActualSource
import ColdStartV13.VisitGeneralHardClosed
import ColdStartV13.VisitGeneralHardPositionMark
import ColdStartV13.VisitGeneralHardCorrection
import ColdStartV13.VisitGeneralGainMatrix
namespace ColdStartV13.VisitGeneralHardActualSource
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


open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainMatrix ColdStartV13.VisitHardActualSource
theorem source_position (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A J : X→ℝ) (hA : Measurable A) (hJ : C1Poly J)
    (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {gain dg : ℝ→ℝ} {a v m η : ℝ} (Wg : Chart gain dg a v m η)
    (hHi : ∀x, κ x = retainedLaw (K₀ x) (gain v))
    (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1) 
    {b C : ℝ} (hb : 0<b) (hC : 0≤C) (n : ℕ) {D : ℝ} (hD : 0≤D) (N : X→Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1)
    (hNc : Continuous N) (f : ℝ→S→Y) (F : S→Y) (hf : VisitGeneralActualEasyRead.ProjectedMark ν κ a (time gain v) F f)
    (hfM : Measurable (Function.uncurry f)) (hfJ : Measurable (fun s : ℝ×S => jac (fun o => f s.1 (s.2.1,o)) s.2.2)) (hNPJ : C1Poly N) :
    let β := gain v
    let t := time gain v
    let U := relativeJointLog K₀ A β
    let H := fun z : S => upperPositionScore U z.1 z.2
    let G := fun p => Function.uncurry (relativeJointLog K₀ A (exp (-t p)*β))
    let g := fun p => posScore (G p)
    let E := fun p => ∫ z, cross G N f (p,z) ∂retainedLower (ν ⊗ₘ κ) (t p)
    (∀ᵐ z ∂(volume : Measure X).prod volume,
      exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)) ≤ C*exp (-b*‖z‖^2)) →
    ContDiff ℝ 2 (Function.uncurry U) → (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖≤D*(1+‖z‖)^n) →
    (∀p∈Icc a (a+1), Primitive (G p) (f p)) → Measurable (Function.uncurry g) →
    Measurable (fun s : ℝ×S => jac (fun o => g s.1 (s.2.1,o)) s.2.2) →
    WindowJets J G a →
    (∫p, ∫z, hard G N f p z ∂retainedLower (ν ⊗ₘ κ) (t p) ∂bumpLaw a χ) =
      VisitGeneralHardClosed.endpt (ν ⊗ₘ κ) J N G F t a χ - ∫p, E p ∂bumpLaw a χ ∧
    |∫p, E p ∂bumpLaw a χ| ≤
      (1+4*(10+v/(2*η))+v^2/m/2)*√(∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ)*√(∫ z, ‖H z‖^2 ∂ν ⊗ₘ κ) := by
  intro β t U H G g E hTail hU hgrad hP hg hj j
  have hvv : v∈Icc a v := ⟨by linarith [Wg.gap],le_rfl⟩
  have hη := Wg.positiveNoise
  have hvp := Wg.start.trans_le hvv.1
  have htM : Measurable t := measurable_const.sub (Real.measurable_log.comp Wg.measurable)
  have htp (p : ℝ) (hp : p∈Icc a (a+1)) : 0<t p := (attenuation Wg.toWindow hp).1
  have hbta : β^2<1 := by have hn := (Wg.bounds hvv).1; change (gain v)^2<1; linarith
  have hbpos : 0<β := Wg.positive _ hvv
  have hmJ := hJ.1.continuous.measurable
  let q := fun z : S => ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)))
  have hμ := upper_joint_density ν κ K₀ A J hA hmJ hν β hbta hU.continuous.measurable hHi
  have hqt : ∀ᵐ z ∂(volume : Measure X).prod volume, q z≤ENNReal.ofReal (C*exp (-b*‖z‖^2)) :=
    hTail.mono fun _ hz => ENNReal.ofReal_le_ofReal hz
  have hm : HasMoment (ν ⊗ₘ κ) := hμ ▸ VisitAdjointDensityMoment.pair_density_exponential_moment hb hC q hqt
  have heq (p : ℝ) (hp : p∈Icc a (a+1)) : G p = Function.uncurry (relativeJointLog K₀ A (gain p)) := by
    dsimp only [G,t,β]; rw [(attenuation Wg.toWindow hp).2]
  have hd : VisitGeneralHardClosed.LowerData (ν ⊗ₘ κ) J refLog G t a := by
    refine ⟨?_,j.tails,j.logP,j.wDM,j.wDDM,j.jets⟩
    intro p hp
    have hme := (hP p hp).logC.continuous.measurable
    rw [heq p hp] at hme ⊢
    exact VisitGeneralGainObservation.joint_lower ν K₀ κ A J hA hmJ hν Wg.toWindow hp hη Wg.noise hHi hme
  have hu : VisitGeneralActualEasyRead.ProjectedMark ν κ a t H g :=
    VisitGeneralHardPositionMark.actual_position_mark ν K₀ κ A t htp hbpos hbta hHi (fun x=>exp (-J x))
      (Real.continuous_exp.comp hJ.1.continuous.neg) (fun _=>exp_pos _) q hμ hb hC hqt n hD
      (fun _=>rfl) hU hgrad (fun p hp=>(hP p hp).logC)
  let R := 10+v/(2*η)
  have hR : 10≤R := le_add_of_nonneg_right (div_nonneg hvp.le (by positivity))
  let ρ := fun p x => retainedLaw (K₀ x) (gain p)
  have ho (p : ℝ) (hp : p∈Icc a (a+1)) (x : X) : ρ p x = ((κ x).prod (stdGaussian X)).map (OUGradientBudget.observedPair (t p)) := by
    rw [hHi]
    exact (VisitGeneralGainObservation.observed (K₀ x) Wg.toWindow hp (by nlinarith [sq_nonneg (β-1)] : β≤1)).symm
  have hs (p : ℝ) (hp : p∈Icc a (a+1)) (x : X) : Nonempty (GibbsSection (ρ p x) (fun o => momentumBlock (momScore (G p)) (x,o)) R) := by
    have hpv := hp.2.trans Wg.gap.le
    have hpg : p∈Icc a v := ⟨hp.1,hpv⟩
    have hl := (hP p hp).logC
    rw [heq p hp] at hl ⊢
    obtain ⟨sc⟩ := VisitGeneralGainRegression.source_section K₀ A (Wg.start.trans_le hp.1) hη (Wg.noise p hpg) x hl
    have hdom : p/(2*η) ≤ R := by
      refine (div_le_div_of_nonneg_right hpv (by positivity : 0≤2*η)).trans ?_
      dsimp [R]; linarith
    exact ⟨⟨sc.W,sc.smooth,sc.normInt,sc.law,sc.q,fun z y=>
      (mul_le_mul_of_nonneg_right (by linarith : -(2*R) ≤ -(2*(p/(2*η)))) (sq_nonneg ‖y‖)).trans (sc.lower z y)⟩⟩
  obtain ⟨hEI,hEb⟩ := VisitGeneralHardCorrection.selected_source_correction ν κ Wg.toWindow htM hR χ hχ ρ ho hm
    G N hN f F H hf hu (hfM.norm.pow_const 2) hfJ (hg.norm.pow_const 2) hj hP hs (cross_meas G N hNc f hfM hg j.wDM)
  exact ⟨VisitGeneralHardClosed.closed_identity ν κ t htM (fun p hp=>(htp p hp).le) χ hχ J refLog hJ reference_differentiable
    N hNPJ G f F hf hd hP hm hEI, hEb⟩
end
end ColdStartV13.VisitGeneralHardActualSource
#print axioms ColdStartV13.VisitGeneralHardActualSource.source_position
