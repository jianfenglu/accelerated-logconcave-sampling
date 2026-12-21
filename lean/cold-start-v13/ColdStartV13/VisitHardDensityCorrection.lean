import ColdStartV13.VisitHardJointCorrection
import ColdStartV13.VisitHardActualPositionMark
namespace ColdStartV13.VisitHardDensityCorrection
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitInterpolatedSelectedOperator
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitRetainedPositionScore
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitHardSourceWindow ColdStartV13.VisitHardJointCorrection
open ColdStartV13.VisitHardActualPositionMark ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitHardCorrectionWindow (jac)
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory ENNReal
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 290000
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)

omit [DecidableEq I] in
theorem cross_meas (L : ℝ→S→ℝ) (N : X→Y→L[ℝ]X) (hN : Continuous N) (f : ℝ→S→Y)
    (hf : Measurable (Function.uncurry f)) (hu : Measurable (fun s : ℝ×S => posScore (L s.1) s.2))
    (hW : Measurable (fun s : ℝ×S => fderiv ℝ (momScore (L s.1)) s.2)) :
    Measurable (cross L N f) := by
  let Q := fun s : ℝ×S => momentumBlock (momScore (L s.1)) s.2
  have hQ : Measurable Q := (momentumSlot (I:=I)).continuous.measurable.comp hW
  have hV : Measurable (fun s : ℝ×S => N s.2.1 (f s.1 s.2)) :=
    (Continuous.measurable (continuous_fst.clm_apply continuous_snd)).comp
      ((hN.measurable.comp (measurable_fst.comp measurable_snd)).prodMk hf)
  have hU : Measurable (fun s : ℝ×S => Q s (posScore (L s.1) s.2)) :=
    (Continuous.measurable (continuous_fst.clm_apply continuous_snd)).comp (hQ.prodMk hu)
  exact (hV.stronglyMeasurable.inner hU.stronglyMeasurable).measurable

/-- The physical signed correction with no postulated position projection,
upper moment, lower Hessian, correction price, or conditional Fubini. -/
theorem physical_density_correction (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A : X→ℝ)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hHi : ∀x, κ x = retainedLaw (K₀ x) (absoluteGain c v))
    (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1) (R : X→ℝ) (hR : Continuous R) (hRpos : ∀x, 0<R x)
    (q : S→ℝ≥0∞) (hμ : ν ⊗ₘ κ = ((volume : Measure X).prod volume).withDensity q)
    {b C : ℝ} (hb : 0<b) (hC : 0≤C)
    (hTail : ∀ᵐ z ∂(volume : Measure X).prod volume, q z≤ENNReal.ofReal (C*exp (-b*‖z‖^2)))
    (n : ℕ) {D : ℝ} (hD : 0≤D) (N : X→Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1)
    (hNc : Continuous N) (f : ℝ→S→Y) (F : S→Y) (hf : ProjectedMark ν κ c a v F f)
    (hfM : Measurable (Function.uncurry f)) :
    let β := absoluteGain c v
    let t := ouPrecisionClock c v
    let U := relativeJointLog K₀ A β
    let H := fun z : S => upperPositionScore U z.1 z.2
    let G := fun p => Function.uncurry (relativeJointLog K₀ A (exp (-t p)*β))
    let g := fun p => posScore (G p)
    let E := fun p => ∫ z, cross G N f (p,z) ∂retainedLower (ν ⊗ₘ κ) (t p)
    (∀ z, q z=ENNReal.ofReal (R z.1*(stdDensity z.2*exp (U z.1 z.2)))) →
    ContDiff ℝ 2 (Function.uncurry U) → (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖≤D*(1+‖z‖)^n) →
    (∀p∈Icc a (a+1), Primitive (G p) (f p)) → Measurable (Function.uncurry g) →
    Measurable (fun s : ℝ×S => jac (fun o => g s.1 (s.2.1,o)) s.2.2) →
    Measurable (fun s : ℝ×S => fderiv ℝ (momScore (G s.1)) s.2) →
    Integrable E (bumpLaw a χ) ∧ |∫p, E p ∂bumpLaw a χ| ≤
      (1+4*v+4*v^2)*√(∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ)*√(∫ z, ‖H z‖^2 ∂ν ⊗ₘ κ) := by
  intro β t U H G g E hden hU hgrad hP hg hJ hw
  have hav : a+1<v := by linarith [hv.1]
  have hv₀ : 10≤v := by linarith
  have hβ₀ : 0<β := physical_gain_positive hc hc' hv₀
  have hB : β^2<1 := by
    have e := (by positivity : 0<1/(2*v)).trans_le (physical_noise_lower hc hc' hv₀)
    change 0<1-β^2 at e
    linarith
  have hfamily (x : X) : κ x = physicalMomentumLaw (K₀ x) c v := (hHi x).trans
    (physical_law_is_absolute_observation (K₀ x) c v).symm
  have hm : HasMoment (ν ⊗ₘ κ) := hμ ▸ VisitAdjointDensityMoment.pair_density_exponential_moment hb hC q hTail
  have hu : ProjectedMark ν κ c a v H g :=
    actual_position_mark ν K₀ κ A hc hc' ha hv hβ₀ hB hHi R hR hRpos q hμ
      hb hC hTail n hD hden hU hgrad (fun p hp => (hP p hp).logC) (hg.norm.pow_const 2) hJ
  exact physical_signed_correction ν K₀ κ A hc hc' ha hav χ hχ hfamily hm N hN f F H hf hu hP
    (cross_meas G N hNc f hfM hg hw)

/-- The interpolated signed correction with no postulated position projection,
upper moment, lower Hessian, correction price, or conditional Fubini. -/
theorem interpolated_density_correction (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A : X→ℝ)
    {a k h v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (hWin : h*(v+2)≤3/2)
    (hHi : ∀x, κ x = retainedLaw ((normalizedKernel K₀ k h) x) (scaledGain k h v))
    (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1) (R : X→ℝ) (hR : Continuous R) (hRpos : ∀x, 0<R x)
    (q : S→ℝ≥0∞) (hμ : ν ⊗ₘ κ = ((volume : Measure X).prod volume).withDensity q)
    {b C : ℝ} (hb : 0<b) (hC : 0≤C)
    (hTail : ∀ᵐ z ∂(volume : Measure X).prod volume, q z≤ENNReal.ofReal (C*exp (-b*‖z‖^2)))
    (n : ℕ) {D : ℝ} (hD : 0≤D) (N : X→Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1)
    (hNc : Continuous N) (f : ℝ→S→Y) (F : S→Y) (hf : ProjectedMark ν κ 0 a v F f)
    (hfM : Measurable (Function.uncurry f)) :
    let β := scaledGain k h v
    let t := ouPrecisionClock 0 v
    let U := relativeJointLog (normalizedKernel K₀ k h) A β
    let H := fun z : S => upperPositionScore U z.1 z.2
    let G := fun p => Function.uncurry (relativeJointLog (normalizedKernel K₀ k h) A (exp (-t p)*β))
    let g := fun p => posScore (G p)
    let E := fun p => ∫ z, cross G N f (p,z) ∂retainedLower (ν ⊗ₘ κ) (t p)
    (∀ z, q z=ENNReal.ofReal (R z.1*(stdDensity z.2*exp (U z.1 z.2)))) →
    ContDiff ℝ 2 (Function.uncurry U) → (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖≤D*(1+‖z‖)^n) →
    (∀p∈Icc a (a+1), Primitive (G p) (f p)) → Measurable (Function.uncurry g) →
    Measurable (fun s : ℝ×S => jac (fun o => g s.1 (s.2.1,o)) s.2.2) →
    Measurable (fun s : ℝ×S => fderiv ℝ (momScore (G s.1)) s.2) →
    Integrable E (bumpLaw a χ) ∧ |∫p, E p ∂bumpLaw a χ| ≤
      (1+4*v+4*v^2)*√(∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ)*√(∫ z, ‖H z‖^2 ∂ν ⊗ₘ κ) := by
  intro β t U H G g E hden hU hgrad hP hg hJ hw
  have hav : a+1<v := by linarith [hv.1]
  have hv₀ : 10≤v := by linarith
  have hβ := scaled_gain_bounds hk hk' hh hh' hv₀ hWin
  have hB : β^2<1 := by
    have e := (by positivity : 0<3/(4*(1+v))).trans_le hβ.2.2.1
    change 0<1-β^2 at e
    linarith
  have hβ₀ : 0<β := hβ.1
  have hfamily (x : X) : κ x = interpolatedLaw (K₀ x) k h v := by
    rw [hHi,normalizedKernel_apply]
    exact (interpolated_law_eq_gainLaw (K₀ x) hk hv₀).symm
  have hm : HasMoment (ν ⊗ₘ κ) := hμ ▸ VisitAdjointDensityMoment.pair_density_exponential_moment hb hC q hTail
  have hu : ProjectedMark ν κ 0 a v H g :=
    actual_position_mark ν (normalizedKernel K₀ k h) κ A (by norm_num) (by norm_num) ha hv hβ₀ hB hHi R hR hRpos q hμ
      hb hC hTail n hD hden hU hgrad (fun p hp => (hP p hp).logC) (hg.norm.pow_const 2) hJ
  exact interpolated_signed_correction ν K₀ κ A hk hk' hh hh' ha hav hWin χ hχ hfamily hm N hN f F H hf hu hP
    (cross_meas G N hNc f hfM hg hw)

end
end ColdStartV13.VisitHardDensityCorrection
#print axioms ColdStartV13.VisitHardDensityCorrection.physical_density_correction
#print axioms ColdStartV13.VisitHardDensityCorrection.interpolated_density_correction
