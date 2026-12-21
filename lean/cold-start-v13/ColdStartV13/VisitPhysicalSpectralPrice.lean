import ColdStartV13.VisitPhysicalMomentumLower
import ColdStartV13.VisitPhysicalPayoffSupport
import ColdStartV13.VisitPhysicalRidgeEnergy
import ColdStartV13.VisitClockPriceIntegral
import ColdStartV13.VisitMomentumObservationPair
import ColdStartV13.VisitMomentumLocalConsumer
import ColdStartV13.VisitOperatorTail
import ColdStartV13.VisitPhysicalTrace

/-! The Appendix B spectral price for the genuine averaged spare
momentum matrix, not an abstract matrix-valued comparison. -/
namespace ColdStartV13.VisitPhysicalSpectralPrice
open Real MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPhysicalMomentumMatrix ColdStartV13.VisitPhysicalMomentumLower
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

open ColdStartV13.VisitPhysicalPayoffSupport

set_option maxHeartbeats 400000 in
theorem physicalMomentumWindowPrice (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {c a u v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hu : a ≤ u) (huv : u < v) (hLen : u-a ≤ 1)
    {f : V I → Mat I} (hf : StronglyMeasurable f) {C : ℝ} (hF : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) (hd : 0 < dimension I)
    (hm : 0 < meanTrace (physicalMomentumLaw μ c v) f) :
    let m := meanTrace (physicalMomentumLaw μ c v) f
    (∫ p in Icc a u, χ p*physicalMomentumPayoff μ f c v p) ≤ m+4*v^2*m*log (dimension I/m) := by
  dsimp only
  let ν := physicalMomentumLaw μ c v
  let ρ := (volume : Measure ℝ).restrict (Icc a u)
  let m := meanTrace ν f
  let d := dimension I
  have hv : 0 ≤ v := by linarith
  have : IsProbabilityMeasure ν := by
    unfold ν physicalMomentumLaw
    have : IsProbabilityMeasure (scaledPrior μ c v) := (Measure.isProbabilityMeasure_map_iff
      (show AEMeasurable (fun x : V I => absoluteGain c v • x) μ from by fun_prop)).mpr inferInstance
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hρ : ρ.real univ ≤ 1 := by
    rw [Measure.real_def,show ρ = volume.restrict (Icc a u) from rfl,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]
    exact hLen
  let r := fun η p => regularizedOUintegrand ν f η (ouPrecisionClock c v p)
  let K := fun η => 8*v^2*(ridgeUpper d m η-ridgeLower d m η)
  have hNarrow (η : ℝ) (hη : 0 < η) : 0 ≤ ridgeUpper d m η-ridgeLower d m η := by
    obtain ⟨hL,hU⟩ := heat_entropy_exact_range ν f hf hF hPSD hη hd (by norm_num : 0 < (1:ℝ))
    exact sub_nonneg.mpr (hL.trans hU)
  have hN (η : ℝ) (hη : 0 < η) : 0 ≤ K η :=
    mul_nonneg (by positivity) (hNarrow η hη)
  have hE (η : ℝ) (hη : 0 < η) : (∫⁻ p, r η p ∂ρ) ≤ ENNReal.ofReal (K η) := by
    have hT := true_matrix_budget_endpoints ν f hf hF hPSD hη hd
    have hClock := clock_lintegral_transfer hc₀ hc₁ ha hu huv (regularizedOUintegrand ν f η)
    unfold K
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8*v^2)]
    exact hClock.trans (by gcongr; exact hT)
  have hPoint (η : ℝ) (hη : 0 < η) : ∀ᵐ p ∂ρ, r η p ≠ ⊤ →
      physicalMomentumPayoff μ f c v p ≤ m+(1/2)*(r η p).toReal+η*(d*(1+2*v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp hfinite
    have ht := clock_image_positive hc₀ hc₁ ha hu huv ⟨p,hp,rfl⟩
    have hPair := physical_observation_pairings μ hc₀ hc₁ (ha.trans hp.1) (hp.2.trans huv.le)
      rfl ht f hf hF hPSD
    have hU := actual_local_momentum_payoff μ hc₀ hc₁ (ha.trans hp.1) (hp.2.trans huv.le)
      rfl ht f hf hF hPSD hη hfinite
    rw [moment_payoff_product_eq]
    change (∫ z : Ω, momentumPair (physicalMomentumPotential μ c p) (ouObserved (ouPrecisionClock c v p) z)
      (f (priorPoint z)) ∂(coupledLaw ν)) ≤ _
    rw [hPair.1]
    change (∫ x, momentumPair (physicalMomentumPotential μ c p) x
      (ouMark ν f (ouPrecisionClock c v p) x) ∂(physicalMomentumLaw μ c p)) ≤
      (∫ x, traceCLM (ouMark ν f (ouPrecisionClock c v p) x) ∂(physicalMomentumLaw μ c p)) +
        (1/2)*(r η p).toReal+η*d*(1+2*p) at hU
    rw [hPair.2] at hU
    refine hU.trans ?_
    change m+(1/2)*(r η p).toReal+η*d*(1+2*p) ≤ m+(1/2)*(r η p).toReal+η*(d*(1+2*v))
    rw [←mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith [hp.2.trans huv.le])
      (mul_nonneg hη.le hd.le)) _
  have hLim : Tendsto K (𝓝 (0:ℝ)) (𝓝 (8*v^2*(m*log (d/m)))) :=
    (ridge_range_limit hd hm).const_mul _
  have hP := selected_payoff_unregularized ρ hρ (physicalMomentPayoff_integrable μ hc₀ hc₁ ha hu huv hf hF)
    hχ hB hm.le (show 0 ≤ d*(1+2*v) from mul_nonneg hd.le (by linarith)) hN hLim
    (fun η hη => actual_ridge_price_aemeasurable ν f hf hF hPSD hη hc₀ hc₁ ha hu huv)
    hE hPoint
  exact hP.trans_eq (by ring)

end
end ColdStartV13.VisitPhysicalSpectralPrice

open ColdStartV13.VisitPhysicalSpectralPrice
#print axioms physicalMomentumWindowPrice
