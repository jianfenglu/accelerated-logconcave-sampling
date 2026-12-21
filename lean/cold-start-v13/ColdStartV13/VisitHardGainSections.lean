import ColdStartV13.VisitHardSourceWindow
import ColdStartV13.VisitInterpolatedSelectedOperator

namespace ColdStartV13.VisitHardGainSections
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardSourceWindow (GibbsSection)
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitSelectedMomentumQ
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMomentumForm
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.OUGradientBudget
open ColdStartV13.VisitInterpolatedMomentumLaw ColdStartV13.VisitInterpolatedMomentumPotential
open ColdStartV13.VisitInterpolatedSelectedOperator ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitInterpolatedMomentumPrice
open ColdStartV13.RetainedWarmLikelihood (ell)
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

/-- The literal lower log Hessian, actual Gibbs normalizer and regression
bound required by the hard correction for the physical branch. -/
theorem physical_gibbs_section (K : Kernel X X) [IsMarkovKernel K] (A : X→ℝ)
    {c p v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (hp : 10≤p) (hpv : p≤v) (x : X) :
    let L := Function.uncurry (relativeJointLog K A (exp (-ouPrecisionClock c v p)*absoluteGain c v))
    ContDiff ℝ 2 L → Nonempty (GibbsSection (physicalMomentumLaw (K x) c p)
      (fun o => momentumBlock (momScore L) (x,o)) p) := by
  intro L hL
  obtain ⟨hZ,hLaw⟩ := physical_momentum_law_eq_gibbs (K x) hc hc' hp
  have hW := physical_momentum_contDiff (K x) hc hc' hp
  refine ⟨⟨_,hW,hZ,hLaw,lower_joint_momentum_block K A hc hc' hp hpv hL x,fun z y => ?_⟩⟩
  exact (physical_momentum_Q_lower (K x) hc hc' hp z y).trans_eq (q_uses_actual_hessian _ hW z y)

/-- Same statement for the normalized two-projection interpolated family.
In particular its relative log and absolute row potential are not assumed equal. -/
theorem interpolated_gibbs_section (K : Kernel X X) [IsMarkovKernel K] (A : X→ℝ)
    {k h p v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (hp : 10≤p) (hpv : p≤v) (hWin : h*(v+2)≤3/2) (x : X) :
    let K' := normalizedKernel K k h
    let L := Function.uncurry (relativeJointLog K' A (exp (-ouPrecisionClock 0 v p)*scaledGain k h v))
    ContDiff ℝ 2 L → Nonempty (GibbsSection (interpolatedLaw (K x) k h p)
      (fun o => momentumBlock (momScore L) (x,o)) p) := by
  intro K' L hL
  have hw : h*(p+2)≤3/2 := (mul_le_mul_of_nonneg_left (by linarith) hh).trans hWin
  have hn := scaled_noise_positive hk hk' hh hh' hp hw
  have hvg := (scaled_gain_bounds hk hk' hh hh' (hp.trans hpv) hWin).1
  have hpg := (scaled_gain_bounds hk hk' hh hh' hp hw).1
  have hgain : exp (-ouPrecisionClock 0 v p)*scaledGain k h v = scaledGain k h p := by
    rw [←scaled_clock_eq hk hp (hp.trans hpv),neg_sub,exp_sub,exp_log hpg,exp_log hvg]
    exact div_mul_cancel₀ _ hvg.ne'
  obtain ⟨hW,hZ,hLaw,hLo⟩ := interpolated_momentum_curvature (K x) hk hk' hh hh' hp hw
  refine ⟨⟨_,hW,hZ,hLaw,fun o => ?_,hLo⟩⟩
  apply momentum_block_q_of_section _ hL _ _ _ hW (A x-Real.log (HeatEquation.prefactor X 1))
  intro y
  change A x + ell (normalizedKernel K k h x) (exp (-ouPrecisionClock 0 v p)*scaledGain k h v) y = _
  rw [normalizedKernel_apply,hgain,ell_eq_gain_relative _ hn.le]
  unfold interpolatedPotential
  ring

omit [DecidableEq I] in
theorem physical_observed_family (K Khi : Kernel X X) [IsMarkovKernel K]
    {a v c : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : a+1<v)
    (hHi : ∀ x, Khi x = physicalMomentumLaw (K x) c v) (p : ℝ) (hD : p∈Icc a (a+1)) (x : X) :
    physicalMomentumLaw (K x) c p = ((Khi x).prod Γ).map (observedPair (ouPrecisionClock c v p)) := by
  rw [hHi]
  exact physical_lower_law_matches_observedPair _ hc hc' (ha.trans hD.1) (hD.2.trans hv.le)
    (clock_image_positive hc hc' ha (by linarith : a≤a+1) hv ⟨p,hD,rfl⟩).le

omit [DecidableEq I] in
theorem interpolated_observed_family (K Khi : Kernel X X) [IsMarkovKernel K]
    {a k h v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : a+1<v) (hWin : h*(v+2)≤3/2)
    (hHi : ∀ x, Khi x = interpolatedLaw (K x) k h v) (p : ℝ) (hD : p∈Icc a (a+1)) (x : X) :
    interpolatedLaw (K x) k h p = ((Khi x).prod Γ).map (observedPair (ouPrecisionClock 0 v p)) := by
  rw [hHi]
  exact interpolated_lower_law_observedPair _ hk hk' hh hh' (ha.trans hD.1) (hD.2.trans hv.le) hWin

end
end ColdStartV13.VisitHardGainSections
#print axioms ColdStartV13.VisitHardGainSections.physical_gibbs_section
#print axioms ColdStartV13.VisitHardGainSections.interpolated_gibbs_section
#print axioms ColdStartV13.VisitHardGainSections.interpolated_observed_family
