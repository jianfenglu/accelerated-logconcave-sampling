import ColdStartV13.VisitHardClosedIdentity
import ColdStartV13.VisitHardActualLowerLaw

namespace ColdStartV13.VisitHardActualSource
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

omit [DecidableEq I] in
theorem upper_joint_density (ν : Measure X) [IsProbabilityMeasure ν] (κ K₀ : Kernel X X)
    [IsMarkovKernel κ] [IsMarkovKernel K₀] (A J : X→ℝ) (hA : Measurable A) (hJ : Measurable J)
    (hν : ν=(volume : Measure X).withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    (g : ℝ) (hg : g^2<1) (hL : Measurable (Function.uncurry (relativeJointLog K₀ A g)))
    (hobs : ∀x, κ x=retainedLaw (K₀ x) g) :
    ν ⊗ₘ κ = ((volume : Measure X).prod volume).withDensity (fun z =>
      ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (relativeJointLog K₀ A g z.1 z.2)))) := by
  let W := fun x : X => ENNReal.ofReal (exp (A x-J x))
  let R := fun x o : X => ENNReal.ofReal (stdDensity o) * ENNReal.ofReal (exp (ell (K₀ x) g o))
  let B : Kernel X X := Kernel.const X volume
  have hW : Measurable W := (hA.sub hJ).exp.ennreal_ofReal
  have hstd : Measurable (stdDensity : X→ℝ) := by unfold stdDensity; fun_prop
  have hE : Measurable (fun z : S => ell (K₀ z.1) g z.2) := by
    have eq : (fun z : S => ell (K₀ z.1) g z.2) =
      (fun z => Function.uncurry (relativeJointLog K₀ A g) z - A z.1) := by
      funext z; simp [relativeJointLog,Function.uncurry]
    rw [eq]
    exact hL.sub (hA.comp measurable_fst)
  have hR : Measurable (Function.uncurry R) := (hstd.comp measurable_snd).ennreal_ofReal.mul hE.exp.ennreal_ofReal
  have hT : κ = B.withDensity R := by
    ext1 x
    rw [Kernel.withDensity_apply _ hR,Kernel.const_apply]
    rw [hobs,retainedLaw_eq_tilted_reference_density _ hg,stdGaussian_eq_density]
    exact (withDensity_mul (volume : Measure X) hstd.ennreal_ofReal
      (((ell_contDiff (K₀ x) hg).continuous.measurable.exp).ennreal_ofReal)).symm
  have inst : IsSFiniteKernel (B.withDensity R) := hT ▸ (inferInstance : IsSFiniteKernel κ)
  rw [hT,hν]
  change volume.withDensity W ⊗ₘ B.withDensity R = _
  rw [Measure.withDensity_compProd_withDensity hW hR,show (volume : Measure X) ⊗ₘ B = volume.prod volume from Measure.compProd_const]
  congr 1
  funext z
  have hp : 0 < stdDensity z.2 := by unfold stdDensity; positivity
  change ENNReal.ofReal _ * (ENNReal.ofReal _ * ENNReal.ofReal _) = ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_mul (exp_nonneg _)]
  apply congrArg ENNReal.ofReal
  unfold relativeJointLog
  rw [exp_sub,exp_add,exp_neg]; ring


/-- Primitive lower density and score bounds on the selected unit window only. -/
structure WindowJets (J : X→ℝ) (L : ℝ→S→ℝ) (a : ℝ) : Prop where
  tails : ∀p∈Icc a (a+1), ∃ b>0, ∃ C≥0, ∀ᵐ z ∂(volume : Measure S),
    exp (lowerLog J refLog (L p) z) ≤ C*exp (-b*‖z‖^2)
  logP : ∀p∈Icc a (a+1), Poly (fderiv ℝ (L p))
  wDM : Measurable (fun s : ℝ×S => fderiv ℝ (momScore (L s.1)) s.2)
  wDDM : Measurable (fun s : ℝ×S => fderiv ℝ (fderiv ℝ (momScore (L s.1))) s.2)
  jets : ∃D≥0, ∃ n : ℕ, ∀p∈Icc a (a+1), ∀z,
    ‖fderiv ℝ (momScore (L p)) z‖≤D*(1+‖z‖)^n ∧
    ‖fderiv ℝ (fderiv ℝ (momScore (L p))) z‖≤D*(1+‖z‖)^n

theorem physical_source_position (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A J : X→ℝ) (hA : Measurable A) (hJ : C1Poly J)
    (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hHi : ∀x, κ x = retainedLaw (K₀ x) (absoluteGain c v))
    (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1) 
    {b C : ℝ} (hb : 0<b) (hC : 0≤C) (n : ℕ) {D : ℝ} (hD : 0≤D) (N : X→Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1)
    (hNc : Continuous N) (f : ℝ→S→Y) (F : S→Y) (hf : ProjectedMark ν κ c a v F f)
    (hfM : Measurable (Function.uncurry f)) (hNPJ : C1Poly N) :
    let β := absoluteGain c v
    let t := ouPrecisionClock c v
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
      endpt (ν ⊗ₘ κ) J N G F c a v χ - ∫p, E p ∂bumpLaw a χ ∧
    |∫p, E p ∂bumpLaw a χ| ≤
      (1+4*v+4*v^2)*√(∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ)*√(∫ z, ‖H z‖^2 ∂ν ⊗ₘ κ) := by
  intro β t U H G g E hTail hU hgrad hP hg hj j
  have hmJ := hJ.1.continuous.measurable
  have hgap : a+1<v := by linarith [hv.1]
  have hbta : β^2<1 := by
    have hvpos : 0<v := by linarith [hv.1]
    have hn := (by positivity : 0<1/(2*v)).trans_le (physical_noise_lower hc hc' (by linarith [hv.1]:10≤v))
    change 0<1-(absoluteGain c v)^2 at hn
    linarith
  let q := fun z : S => ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)))
  have hμ := upper_joint_density ν κ K₀ A J hA hmJ hν β hbta hU.continuous.measurable hHi
  have hqt : ∀ᵐ z ∂(volume : Measure X).prod volume, q z≤ENNReal.ofReal (C*exp (-b*‖z‖^2)) :=
    hTail.mono fun _ hz => ENNReal.ofReal_le_ofReal hz
  have hd : LowerData (ν ⊗ₘ κ) J refLog G c a v :=
    ⟨fun p hp => physical_lower_reference ν K₀ κ A J hA hmJ hν hc hc' ha hgap hHi p hp
       (hP p hp).logC.continuous.measurable,j.tails,j.logP,j.wDM,j.wDDM,j.jets⟩
  exact physical_moving_position ν K₀ κ A hc hc' ha hv hHi χ hχ
    (fun x => exp (-J x)) (Real.continuous_exp.comp hJ.1.continuous.neg) (fun _ => exp_pos _)
    q hμ hb hC hqt n hD N hN hNc f F hf hfM J refLog hJ reference_differentiable hNPJ
    (fun _ => rfl) hU hgrad hP hg hj j.wDM hd

theorem interpolated_source_position (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A J : X→ℝ) (hA : Measurable A) (hJ : C1Poly J)
    (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {a k h v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (hWin : h*(v+2)≤3/2)
    (hHi : ∀x, κ x = retainedLaw ((normalizedKernel K₀ k h) x) (scaledGain k h v))
    (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1) 
    {b C : ℝ} (hb : 0<b) (hC : 0≤C) (n : ℕ) {D : ℝ} (hD : 0≤D) (N : X→Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1)
    (hNc : Continuous N) (f : ℝ→S→Y) (F : S→Y) (hf : ProjectedMark ν κ 0 a v F f)
    (hfM : Measurable (Function.uncurry f)) (hNPJ : C1Poly N) :
    let β := scaledGain k h v
    let t := ouPrecisionClock 0 v
    let U := relativeJointLog (normalizedKernel K₀ k h) A β
    let H := fun z : S => upperPositionScore U z.1 z.2
    let G := fun p => Function.uncurry (relativeJointLog (normalizedKernel K₀ k h) A (exp (-t p)*β))
    let g := fun p => posScore (G p)
    let E := fun p => ∫ z, cross G N f (p,z) ∂retainedLower (ν ⊗ₘ κ) (t p)
    (∀ᵐ z ∂(volume : Measure X).prod volume,
      exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)) ≤ C*exp (-b*‖z‖^2)) →
    ContDiff ℝ 2 (Function.uncurry U) → (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖≤D*(1+‖z‖)^n) →
    (∀p∈Icc a (a+1), Primitive (G p) (f p)) → Measurable (Function.uncurry g) →
    Measurable (fun s : ℝ×S => jac (fun o => g s.1 (s.2.1,o)) s.2.2) →
    WindowJets J G a →
    (∫p, ∫z, hard G N f p z ∂retainedLower (ν ⊗ₘ κ) (t p) ∂bumpLaw a χ) =
      endpt (ν ⊗ₘ κ) J N G F 0 a v χ - ∫p, E p ∂bumpLaw a χ ∧
    |∫p, E p ∂bumpLaw a χ| ≤
      (1+4*v+4*v^2)*√(∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ)*√(∫ z, ‖H z‖^2 ∂ν ⊗ₘ κ) := by
  intro β t U H G g E hTail hU hgrad hP hg hj j
  have hmJ := hJ.1.continuous.measurable
  have hgap : a+1<v := by linarith [hv.1]
  have hbta : β^2<1 := by
    have hn : 0<1-(scaledGain k h v)^2 := scaled_noise_positive hk hk' hh hh' (by linarith [hv.1]) hWin
    linarith
  let q := fun z : S => ENNReal.ofReal (exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)))
  have hμ := upper_joint_density ν κ (normalizedKernel K₀ k h) A J hA hmJ hν β hbta hU.continuous.measurable hHi
  have hqt : ∀ᵐ z ∂(volume : Measure X).prod volume, q z≤ENNReal.ofReal (C*exp (-b*‖z‖^2)) :=
    hTail.mono fun _ hz => ENNReal.ofReal_le_ofReal hz
  have hd : LowerData (ν ⊗ₘ κ) J refLog G 0 a v :=
    ⟨fun p hp => interpolated_lower_reference ν K₀ κ A J hA hmJ hν hk hk' hh hh' ha hgap hWin hHi p hp
       (hP p hp).logC.continuous.measurable,j.tails,j.logP,j.wDM,j.wDDM,j.jets⟩
  exact interpolated_moving_position ν K₀ κ A hk hk' hh hh' ha hv hWin hHi χ hχ
    (fun x => exp (-J x)) (Real.continuous_exp.comp hJ.1.continuous.neg) (fun _ => exp_pos _)
    q hμ hb hC hqt n hD N hN hNc f F hf hfM J refLog hJ reference_differentiable hNPJ
    (fun _ => rfl) hU hgrad hP hg hj j.wDM hd

end
end ColdStartV13.VisitHardActualSource
#print axioms ColdStartV13.VisitHardActualSource.upper_joint_density
#print axioms ColdStartV13.VisitHardActualSource.physical_source_position
#print axioms ColdStartV13.VisitHardActualSource.interpolated_source_position
