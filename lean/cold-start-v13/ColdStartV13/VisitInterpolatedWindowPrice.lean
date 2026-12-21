import ColdStartV13.VisitInterpolatedMomentumMatrix
import ColdStartV13.VisitPhysicalRidgeEnergy
import ColdStartV13.VisitClockPriceIntegral
import ColdStartV13.VisitMomentumObservationPair
import ColdStartV13.VisitMomentumLocalConsumer
import ColdStartV13.VisitOperatorTail
import ColdStartV13.VisitPhysicalTrace

/-! The Appendix B spectral price for the genuine scaled interpolated
momentum matrix, not an abstract matrix-valued comparison. -/
namespace ColdStartV13.VisitInterpolatedWindowPrice
open Real MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitInterpolatedMomentumMatrix ColdStartV13.VisitInterpolatedMomentumPrice
open ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumPair ColdStartV13.VisitMomentumObservationPair
open ColdStartV13.VisitMomentumLocalConsumer ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.VisitClockPriceIntegral ColdStartV13.VisitClockPayoffFubini ColdStartV13.VisitClockMatrixTest
open ColdStartV13.VisitPhysicalRidgeEnergy ColdStartV13.VisitSpectralClockBudget ColdStartV13.VisitSpectralEvent
open ColdStartV13.VisitMatrixTraceBudget ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitRegularizedKlein ColdStartV13.VisitMatrixEntropyEndpoints
open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget ColdStartV13.HeatMarkCoupling
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ops" I:max => ((V I) →L[ℝ] V I)
local notation "Ω" => (V I×V I)×V I


set_option maxHeartbeats 400000 in
theorem interpolatedMomentumWindowPrice (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {κ h a u v : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 128/127)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (ha : 10 ≤ a)
    (hu : a ≤ u) (huv : u < v) (hLen : u-a ≤ 1) (hWin : h*(v+2) ≤ 3/2)
    {f : V I → Mat I} (hf : StronglyMeasurable f) {C : ℝ} (hF : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) (hd : 0 < dimension I)
    (hm : 0 < meanTrace (interpolatedLaw μ κ h v) f) :
    let m := meanTrace (interpolatedLaw μ κ h v) f
    (∫ p in Icc a u, χ p*interpolatedMomentumPayoff μ f κ h v p) ≤ m+4*v^2*m*log (dimension I/m) := by
  dsimp only
  let ν := interpolatedLaw μ κ h v
  let ρ := (volume : Measure ℝ).restrict (Icc a u)
  let m := meanTrace ν f
  let d := dimension I
  have hv : 0 ≤ v := by linarith
  let : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hρ : ρ.real univ ≤ 1 := by
    rw [Measure.real_def,show ρ = volume.restrict (Icc a u) from rfl,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]
    exact hLen
  let r := fun η p => regularizedOUintegrand ν f η (ouPrecisionClock 0 v p)
  let K := fun η => 8*v^2*(ridgeUpper d m η-ridgeLower d m η)
  have hNarrow (η : ℝ) (hη : 0 < η) : 0 ≤ ridgeUpper d m η-ridgeLower d m η := by
    obtain ⟨hL,hU⟩ := heat_entropy_exact_range ν f hf hF hPSD hη hd (by norm_num : 0 < (1:ℝ))
    exact sub_nonneg.mpr (hL.trans hU)
  have hN (η : ℝ) (hη : 0 < η) : 0 ≤ K η :=
    mul_nonneg (by positivity) (hNarrow η hη)
  have hE (η : ℝ) (hη : 0 < η) : (∫⁻ p, r η p ∂ρ) ≤ ENNReal.ofReal (K η) := by
    have hT := true_matrix_budget_endpoints ν f hf hF hPSD hη hd
    have hClock := clock_lintegral_transfer (by norm_num : 0 ≤ (0:ℝ)) (by norm_num) ha hu huv (regularizedOUintegrand ν f η)
    unfold K
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8*v^2)]
    exact hClock.trans (by gcongr; exact hT)
  have hPoint (η : ℝ) (hη : 0 < η) : ∀ᵐ p ∂ρ, r η p ≠ ⊤ →
      interpolatedMomentumPayoff μ f κ h v p ≤ m+(1/2)*(r η p).toReal+η*(d*(1+2*v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp hfinite
    have ht := clock_image_positive (by norm_num : 0 ≤ (0:ℝ)) (by norm_num) ha hu huv ⟨p,hp,rfl⟩
    have hU := interpolated_ridge_payoff μ hκ hκ₁ hh hh₁ (ha.trans hp.1) (hp.2.trans huv.le)
      hWin rfl ht f hf hF hPSD hη hfinite
    refine hU.trans ?_
    change m+(1/2)*(r η p).toReal+η*d*(1+2*p) ≤ m+(1/2)*(r η p).toReal+η*(d*(1+2*v))
    rw [←mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith [hp.2.trans huv.le])
      (mul_nonneg hη.le hd.le)) _
  have hLim : Tendsto K (𝓝 (0:ℝ)) (𝓝 (8*v^2*(m*log (d/m)))) :=
    (ridge_range_limit hd hm).const_mul _
  have hI := (interpolatedClockT_pairing μ hχ hB hκ hκ₁ hh hh₁ ha hu huv hWin hf hF).1
  have hP := selected_payoff_unregularized ρ hρ hI
    hχ hB hm.le (show 0 ≤ d*(1+2*v) from mul_nonneg hd.le (by linarith)) hN hLim
    (fun η hη => actual_ridge_price_aemeasurable ν f hf hF hPSD hη (by norm_num : 0 ≤ (0:ℝ)) (by norm_num) ha hu huv)
    hE hPoint
  exact hP.trans_eq (by ring)

end
end ColdStartV13.VisitInterpolatedWindowPrice

open ColdStartV13.VisitInterpolatedWindowPrice
#print axioms interpolatedMomentumWindowPrice
