import ColdStartV13.VisitInterpolatedMomentumPotential
import ColdStartV13.VisitGaussianHessianL1
import ColdStartV13.VisitMomentumFibreConsumer
import ColdStartV13.VisitMomentumFibrePair
import ColdStartV13.VisitGaussianFibreClock

/-! For the actual two-projection interpolated read, use the genuine
conditional Hessian and Gaussian-posterior entry integrability in the
matrix Bochner energy price. -/
namespace ColdStartV13.VisitInterpolatedMomentumPrice

open MeasureTheory ProbabilityTheory Real Finset InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.VisitGainFamilyPotential ColdStartV13.VisitGainFamilyObservation
open ColdStartV13.VisitInterpolatedMomentumPotential ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMomentumPair ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumFibreConsumer ColdStartV13.VisitMomentumFibrePair
open ColdStartV13.VisitGaussianHessianL1 ColdStartV13.VisitParametricGaussianHessian
open ColdStartV13.VisitGaussianFibreClock ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitSpectralClockBudget ColdStartV13.VisitMatrixPosterior ColdStartV13.VisitMatrixTraceBudget
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Γ" => (stdGaussian (V I))

omit [DecidableEq I] in
instance normalizedPrior_probability (μ : Measure (V I)) [IsProbabilityMeasure μ] (κ h : ℝ) :
    IsProbabilityMeasure (normalizedPrior μ κ h) := by
  unfold normalizedPrior
  exact (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun x : V I => (√(1+κ*h^2))⁻¹ • x) μ from by fun_prop)).mpr inferInstance

omit [DecidableEq I] in
instance interpolatedLaw_probability (μ : Measure (V I)) [IsProbabilityMeasure μ] (κ h p : ℝ) :
    IsProbabilityMeasure (interpolatedLaw μ κ h p) := by
  unfold interpolatedLaw
  apply (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  unfold interpolatedRow
  fun_prop

omit [DecidableEq I] in
theorem scaled_noise_positive {κ h p : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 128/127)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (hp : 10 ≤ p) (hWin : h*(p+2) ≤ 3/2) :
    0 < scaledNoise κ h p := by
  have hD : 0 < 1+p := by linarith
  exact (by positivity : 0 < 3/(4*(1+p))).trans_le (scaled_gain_bounds hκ hκ₁ hh hh₁ hp hWin).2.2.1

theorem interpolated_q_entry_integrable (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {κ h p : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 128/127)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (hp : 10 ≤ p) (hWin : h*(p+2) ≤ 3/2) (i j : I) :
    Integrable (qEntry (interpolatedPotential μ κ h p) i j) (interpolatedLaw μ κ h p) := by
  let ν := normalizedPrior μ κ h
  let a := scaledGain κ h p
  let W := interpolatedPotential μ κ h p
  have hV : 0 < 1-a^2 := scaled_noise_positive hκ hκ₁ hh hh₁ hp hWin
  have hW : ContDiff ℝ 2 W := gainPotential_contDiff ν hV
  let e := EuclideanSpace.basisFun I ℝ
  have hg := (gaussian_relative_hessian_L1 (gainPrior ν a) hV (e i) (e j)
    (e.orthonormal.norm_eq_one i) (e.orthonormal.norm_eq_one j)).1
  rw [interpolated_law_eq_gainLaw μ hκ hp,gainLaw_eq_heatLaw]
  refine hg.congr (ae_of_all _ fun x => ?_)
  have hb (i : I) : e i = basisDir i := EuclideanSpace.basisFun_apply I ℝ i
  have hδ := orthonormal_iff_ite.mp e.orthonormal i j
  change ⟪e i,e j⟫-fderiv ℝ (fderiv ℝ W) x (e i) (e j) = qEntry W i j x
  rw [qEntry_hessian_coords W hW,hδ,hb,hb]

def scaledStd (κ h p : ℝ) := √(scaledNoise κ h p)

theorem interpolated_fibreQ_actual (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {κ h p : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 128/127)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (hp : 10 ≤ p) (hWin : h*(p+2) ≤ 3/2) (x : V I) :
    fibreQ (normalizedPrior μ κ h) (scaledGain κ h) (scaledStd κ h) (p,x) =
      qCoordinates (interpolatedPotential μ κ h p) x := by
  ext ij
  let b := EuclideanSpace.basisFun I ℝ
  let W := interpolatedPotential μ κ h p
  have hV := scaled_noise_positive hκ hκ₁ hh hh₁ hp hWin
  have hStd : 0 < scaledStd κ h p := sqrt_pos.mpr hV
  have hW : ContDiff ℝ 2 W := gainPotential_contDiff (normalizedPrior μ κ h) hV
  change ⟪b ij.1,b ij.2⟫ -
    parametricHessian (normalizedPrior μ κ h) (scaledGain κ h) (scaledStd κ h)
      (b ij.1) (b ij.2) (p,x) = qEntry W ij.1 ij.2 x
  rw [parametricHessian_eq _ _ _ _ _ _ _ hStd,qEntry_hessian_coords W hW]
  have hb (i : I) : b i = basisDir i := EuclideanSpace.basisFun_apply I ℝ i
  have hδ := orthonormal_iff_ite.mp b.orthonormal ij.1 ij.2
  rw [hδ,hb,hb]
  rfl

set_option maxHeartbeats 200000 in
theorem interpolated_ridge_payoff (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {κ h p v : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 128/127)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (hp : 10 ≤ p) (hpv : p ≤ v) (hWin : h*(v+2) ≤ 3/2)
    {t : ℝ} (ht : t = ouPrecisionClock 0 v p) (ht₀ : 0 < t)
    (f : V I → Mat I) (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {η : ℝ} (hη : 0 < η)
    (hE : regularizedOUintegrand (interpolatedLaw μ κ h v) f η t ≠ ⊤) :
    let ν := interpolatedLaw μ κ h v
    let W := interpolatedPotential μ κ h p
    let d := (Fintype.card I:ℝ)
    (∫ z : V I×V I, momentumPair W (observedPair t z) (f z.1) ∂ν.prod Γ) ≤
      meanTrace ν f + (1/2)*((regularizedOUintegrand ν f η t).toReal)+η*d*(1+2*p) := by
  dsimp only
  let ν := interpolatedLaw μ κ h v
  let νlow := interpolatedLaw μ κ h p
  let W := interpolatedPotential μ κ h p
  have hWinP : h*(p+2) ≤ 3/2 := (mul_le_mul_of_nonneg_left (by linarith) hh).trans hWin
  have hMap : νlow = (ν.prod Γ).map (observedPair t) :=
    ht.symm ▸ interpolated_lower_law_observedPair μ hκ hκ₁ hh hh₁ hp hpv hWin
  obtain ⟨hW,hZ,hG,hLo⟩ := interpolated_momentum_curvature μ hκ hκ₁ hh hh₁ hp hWinP
  have hQ (i j : I) := interpolated_q_entry_integrable μ hκ hκ₁ hh hh₁ hp hWinP i j
  have hLow (x z : V I) : -(2*p)*‖z‖^2 ≤ ⟪z,toOperator (qCoordinates W x) z⟫ := by
    rw [q_uses_actual_hessian W hW]
    exact hLo x z
  have hP := true_observation_pairings ν νlow W hW hQ ht₀ hMap f hf hB hPSD
  have hF := actual_fibre_momentum_payoff ν νlow W hW hZ hG hQ hLow ht₀ hMap f hf hB hPSD hη hE
  rw [hP.1]
  exact hF.trans_eq (by rw [hP.2])

end
end ColdStartV13.VisitInterpolatedMomentumPrice

open ColdStartV13.VisitInterpolatedMomentumPrice
#print axioms interpolated_q_entry_integrable
#print axioms interpolated_fibreQ_actual
#print axioms interpolated_ridge_payoff
