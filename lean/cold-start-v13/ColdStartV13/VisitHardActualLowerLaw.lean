import ColdStartV13.VisitHardGainSections
import ColdStartV13.VisitHardSignedPrice
import ColdStartV13.VisitActualUpperDensityInputs
import Mathlib.Probability.Kernel.Composition.WithDensity

namespace ColdStartV13.VisitHardActualLowerLaw
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardSignedPosition (lowerLaw lowerLog)
open ColdStartV13.VisitRetainedKernelLaw ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity stdGaussian_eq_density)
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitHardGainSections
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitInterpolatedSelectedOperator
open ColdStartV13.VisitInterpolatedMomentumLaw ColdStartV13.VisitInterpolatedMomentumPrice
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 320000
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

def refLog (y : X) := log (stdDensity y)

theorem reference_differentiable : Differentiable ℝ (refLog (I:=I)) := by
  have h : Differentiable ℝ (stdDensity : X→ℝ) := by
    unfold stdDensity
    have hs : Differentiable ℝ (fun o : X => ‖o‖^2) := (differentiable_id (𝕜:=ℝ) (E:=X)).norm_sq (𝕜:=ℝ)
    have hk : Differentiable ℝ (fun o : X => (-1/2:ℝ)*‖o‖^2) := hs.const_mul _
    have hh : (fun o : X => -‖o‖^2/2) = (fun o : X => (-1/2:ℝ)*‖o‖^2) := funext fun o => by ring
    simp_rw [show ∀o : X, -‖o‖^2/2 = (-1/2:ℝ)*‖o‖^2 from congrFun hh]
    exact (differentiable_const _).mul hk.exp
  exact h.log (fun x => (by unfold stdDensity; positivity : 0<stdDensity x).ne')

/-- Directly multiply the real position marginal density by the exact
observed conditional Gaussian density. No putative joint equality is
assumed between this lower law and the integration-by-parts reference. -/
theorem lower_reference_law (ν : Measure X) [IsProbabilityMeasure ν] (κ K₀ : Kernel X X)
    [IsMarkovKernel κ] [IsMarkovKernel K₀] (A J : X→ℝ) (hA : Measurable A) (hJ : Measurable J)
    (hν : ν=(volume : Measure X).withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    (t g : ℝ) (hg : g^2<1) (hL : Measurable (Function.uncurry (relativeJointLog K₀ A g)))
    (hobs : ∀x, ((κ x).prod Γ).map (OUGradientBudget.observedPair t)=retainedLaw (K₀ x) g) :
    retainedLower (ν ⊗ₘ κ) t = lowerLaw J refLog (Function.uncurry (relativeJointLog K₀ A g)) := by
  let W := fun x : X => ENNReal.ofReal (exp (A x-J x))
  let R := fun x o : X => ENNReal.ofReal (stdDensity o) * ENNReal.ofReal (exp (ell (K₀ x) g o))
  let B : Kernel X X := Kernel.const X volume
  let T := lowerMomentumKernel κ t
  have hW : Measurable W := (hA.sub hJ).exp.ennreal_ofReal
  have hstd : Measurable (stdDensity : X→ℝ) := by unfold stdDensity; fun_prop
  have hE : Measurable (fun z : S => ell (K₀ z.1) g z.2) := by
    have eq : (fun z : S => ell (K₀ z.1) g z.2) =
      (fun z => Function.uncurry (relativeJointLog K₀ A g) z - A z.1) := by
      funext z; simp [relativeJointLog,Function.uncurry]
    rw [eq]
    exact hL.sub (hA.comp measurable_fst)
  have hR : Measurable (Function.uncurry R) := (hstd.comp measurable_snd).ennreal_ofReal.mul hE.exp.ennreal_ofReal
  have ht : Measurable (OUGradientBudget.observedPair (E:=X) t) := by unfold OUGradientBudget.observedPair; fun_prop
  let _ : IsMarkovKernel T := by unfold T lowerMomentumKernel; exact Kernel.IsMarkovKernel.map _ ht
  have hT : T = B.withDensity R := by
    ext1 x
    rw [Kernel.withDensity_apply _ hR,Kernel.const_apply]
    change lowerMomentumKernel κ t x = _
    rw [lowerMomentumKernel_apply,hobs,retainedLaw_eq_tilted_reference_density _ hg,stdGaussian_eq_density]
    exact (withDensity_mul (volume : Measure X) hstd.ennreal_ofReal
      (((ell_contDiff (K₀ x) hg).continuous.measurable.exp).ennreal_ofReal)).symm
  have inst : IsSFiniteKernel (B.withDensity R) := hT ▸ (inferInstance : IsSFiniteKernel T)
  rw [retained_lower_measure_disintegration]
  change ν ⊗ₘ T = _
  rw [hT,hν]
  change volume.withDensity W ⊗ₘ B.withDensity R = _
  rw [Measure.withDensity_compProd_withDensity hW hR,show (volume : Measure X) ⊗ₘ B = volume.prod volume from Measure.compProd_const]
  unfold lowerLaw
  rw [Measure.volume_eq_prod]
  congr 1
  funext z
  have hp : 0 < stdDensity z.2 := by unfold stdDensity; positivity
  change ENNReal.ofReal _ * (ENNReal.ofReal _ * ENNReal.ofReal _) = ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_mul (exp_nonneg _)]
  apply congrArg ENNReal.ofReal
  unfold lowerLog refLog relativeJointLog Function.uncurry
  rw [show log (stdDensity z.2)-J z.1+(A z.1+ell (K₀ z.1) g z.2) =
    (A z.1-J z.1)+(log (stdDensity z.2)+ell (K₀ z.1) g z.2) by ring,
    exp_add,exp_add,exp_log hp]

open ColdStartV13.VisitSelectedMomentumQ (physical_clock_lower_gain)

theorem physical_lower_reference (ν : Measure X) [IsProbabilityMeasure ν] (K κ : Kernel X X)
    [IsMarkovKernel K] [IsMarkovKernel κ] (A J : X→ℝ) (hA : Measurable A) (hJ : Measurable J)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {a c v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : a+1<v)
    (hHi : ∀x, κ x=retainedLaw (K x) (absoluteGain c v)) (p : ℝ) (hp : p∈Icc a (a+1)) :
    let t := ouPrecisionClock c v p
    let L := Function.uncurry (relativeJointLog K A (exp (-t)*absoluteGain c v))
    Measurable L → retainedLower (ν ⊗ₘ κ) t = lowerLaw J refLog L := by
  intro t L hL
  have hp₀ := ha.trans hp.1
  have he := physical_clock_lower_gain hc hc' hp₀ (hp.2.trans hv.le)
  have hn := (by positivity : 0<1/(2*p)).trans_le (physical_noise_lower hc hc' hp₀)
  have hg : (exp (-t)*absoluteGain c v)^2<1 := by rw [he]; change 0<1-(absoluteGain c p)^2 at hn; linarith
  apply lower_reference_law ν κ K A J hA hJ hν t _ hg hL
  intro x
  have hfamily (x : X) := (hHi x).trans (physical_law_is_absolute_observation (K x) c v).symm
  exact (physical_observed_family K κ hc hc' ha hv hfamily p hp x).symm.trans (by
    rw [show exp (-t)*absoluteGain c v = _ from he]
    exact physical_law_is_absolute_observation (K x) c p)

theorem interpolated_lower_reference (ν : Measure X) [IsProbabilityMeasure ν] (K κ : Kernel X X)
    [IsMarkovKernel K] [IsMarkovKernel κ] (A J : X→ℝ) (hA : Measurable A) (hJ : Measurable J)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {a k h v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : a+1<v) (hWin : h*(v+2)≤3/2)
    (hHi : ∀x, κ x=retainedLaw (normalizedKernel K k h x) (scaledGain k h v))
    (p : ℝ) (hp : p∈Icc a (a+1)) :
    let t := ouPrecisionClock 0 v p
    let L := Function.uncurry (relativeJointLog (normalizedKernel K k h) A (exp (-t)*scaledGain k h v))
    Measurable L → retainedLower (ν ⊗ₘ κ) t = lowerLaw J refLog L := by
  intro t L hL
  have hp₀ := ha.trans hp.1
  have hpv := hp.2.trans hv.le
  have hw : h*(p+2)≤3/2 := (mul_le_mul_of_nonneg_left (by linarith) hh).trans hWin
  have hvg := (scaled_gain_bounds hk hk' hh hh' (hp₀.trans hpv) hWin).1
  have hpg := (scaled_gain_bounds hk hk' hh hh' hp₀ hw).1
  have he : exp (-t)*scaledGain k h v = scaledGain k h p := by
    change exp (-ouPrecisionClock 0 v p)*scaledGain k h v = _
    rw [←scaled_clock_eq hk hp₀ (hp₀.trans hpv),neg_sub,exp_sub,exp_log hpg,exp_log hvg]
    exact div_mul_cancel₀ _ hvg.ne'
  have hg : (exp (-t)*scaledGain k h v)^2<1 := by
    rw [he]
    have hn : 0<1-(scaledGain k h p)^2 := scaled_noise_positive hk hk' hh hh' hp₀ hw
    linarith
  apply lower_reference_law ν κ (normalizedKernel K k h) A J hA hJ hν t _ hg hL
  intro x
  have hfamily (x : X) : κ x=interpolatedLaw (K x) k h v := by
    rw [hHi,normalizedKernel_apply]; exact (interpolated_law_eq_gainLaw (K x) hk (hp₀.trans hpv)).symm
  rw [←interpolated_observed_family K κ hk hk' hh hh' ha hv hWin hfamily p hp x,he,normalizedKernel_apply]
  exact interpolated_law_eq_gainLaw (K x) hk hp₀

end
end ColdStartV13.VisitHardActualLowerLaw
#print axioms ColdStartV13.VisitHardActualLowerLaw.lower_reference_law
#print axioms ColdStartV13.VisitHardActualLowerLaw.physical_lower_reference
#print axioms ColdStartV13.VisitHardActualLowerLaw.interpolated_lower_reference
