import ColdStartV13.VisitSelectedSpectralTransport
import ColdStartV13.VisitInterpolatedMomentumLower

namespace ColdStartV13.VisitInterpolatedSelectedOperator
open MeasureTheory ProbabilityTheory Filter Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitSelectedMomentumQ ColdStartV13.VisitSelectedSpectralTransport
open ColdStartV13.VisitPhysicalMomentumMatrix ColdStartV13.VisitInterpolatedMomentumLower
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMomentumForm
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitDerivativeBump ColdStartV13.VisitClockPayoffFubini
open ColdStartV13.VisitGaussianFibreClock ColdStartV13.VisitParametricGaussianHessian
open ColdStartV13.VisitInterpolatedMomentumMatrix ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.VisitInterpolatedMomentumPrice ColdStartV13.VisitInterpolatedMomentumPotential
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitGainFamilyPotential
open ColdStartV13.RetainedWarmLikelihood (ell retainedLaw)
open scoped RealInnerProductSpace ContDiff ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X
local notation "Op" => (X →L[ℝ] X)
local notation "Mat" => (EuclideanSpace ℝ (I×I))

def normalizedKernel (K : Kernel X X) (k h : ℝ) : Kernel X X :=
  K.map (fun y : X => (√(1+k*h^2))⁻¹ • y)

omit [DecidableEq I] in
theorem normalizedKernel_apply (K : Kernel X X) (k h : ℝ) (x : X) :
    normalizedKernel K k h x = normalizedPrior (K x) k h :=
  Kernel.map_apply K (by fun_prop) x

omit [DecidableEq I] in
instance normalizedKernel_markov (K : Kernel X X) [IsMarkovKernel K] (k h : ℝ) :
    IsMarkovKernel (normalizedKernel K k h) := Kernel.IsMarkovKernel.map K (by fun_prop)

omit [DecidableEq I] in
theorem ell_eq_gain_relative (μ : Measure X) {g : ℝ} (hg : 0≤1-g^2) (y : X) :
    ell μ g y = -gainPotential μ g y-Real.log (HeatEquation.prefactor X 1)+‖y‖^2/2 := by
  unfold ell gainPotential
  simp only [HeatEquation.density,HeatEquation.prefactor,HeatEquation.normalizer,HeatEquation.weight,
    GaussianConvolution.smoothedPotential,Real.sq_sqrt hg,norm_sub_rev y,neg_neg]
  rfl

theorem selected_block_eq_interpolated_operator (K : Kernel X X) [IsMarkovKernel K] (A : X→ℝ)
    {k h a v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hav : a+1≤v) (hWin : h*(v+2)≤3/2)
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχ0 : ∀ p,0≤χ p) (x o : X) :
    let K' := normalizedKernel K k h
    let β := scaledGain k h v
    let G := fun p => Function.uncurry (relativeJointLog K' A (exp (-ouPrecisionClock 0 v p)*β))
    let w := fun p => momScore (G p)
    (∀ p∈Icc a (a+1), ContDiff ℝ 2 (G p)) →
    selectedBlock w 0 a v χ o x = interpolatedClockOperator (K x) χ k h a (a+1) v o := by
  intro K' β G w hG
  let g := fun q : ℝ×X => fibreQ (normalizedPrior (K x) k h) (scaledGain k h) (scaledStd k h)
    (q.1,lowerMomentum 0 v q.1 o q.2)
  have hi : selectedBlock w 0 a v χ o x = ∫ q : ℝ×X, toOperator (g q) ∂(bumpLaw a χ).prod Γ := by
    apply integral_congr_ae
    have hm : ∀ᵐ q : ℝ×X ∂(bumpLaw a χ).prod Γ, q.1∈Icc a (a+1) :=
      (Measure.quasiMeasurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).ae (bumpLaw_supported a χ)
    filter_upwards [hm] with q hq
    let p := q.1
    let o' := lowerMomentum 0 v p o q.2
    let W := interpolatedPotential (K x) k h p
    have hp : 10 ≤ p := ha.trans hq.1
    have hpv : p ≤ v := hq.2.trans hav
    have hw : h*(p+2)≤3/2 := (mul_le_mul_of_nonneg_left (by linarith) hh).trans hWin
    have hn := scaled_noise_positive hk hk' hh hh' hp hw
    have hvg := (scaled_gain_bounds hk hk' hh hh' (hp.trans hpv) hWin).1
    have hpg := (scaled_gain_bounds hk hk' hh hh' hp hw).1
    have hgain : exp (-ouPrecisionClock 0 v p)*β = scaledGain k h p := by
      rw [←scaled_clock_eq hk hp (hp.trans hpv),neg_sub,exp_sub,exp_log hpg,exp_log hvg]
      exact div_mul_cancel₀ _ hvg.ne'
    change momentumBlock (momScore (G p)) (x,o') =
      toOperator (fibreQ (normalizedPrior (K x) k h) (scaledGain k h) (scaledStd k h) (p,o'))
    rw [interpolated_fibreQ_actual (K x) hk hk' hh hh' hp hw]
    apply momentum_block_q_of_section _ (hG p hq) _ _ _ (interpolated_momentum_curvature (K x) hk hk' hh hh' hp hw).1
      (A x-Real.log (HeatEquation.prefactor X 1))
    intro y
    change A x + ell (normalizedKernel K k h x) (exp (-ouPrecisionClock 0 v p)*β) y = _
    rw [normalizedKernel_apply,hgain,ell_eq_gain_relative _ hn.le]
    unfold interpolatedPotential
    ring
  rw [hi,bump_prod_operator_integral a χ hχ hχ0 g]
  rfl

end
end ColdStartV13.VisitInterpolatedSelectedOperator
