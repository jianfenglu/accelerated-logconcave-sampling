import ColdStartV13.VisitInterpolatedMomentumPrice
import ColdStartV13.VisitPhysicalMomentumMatrix

/-! Joint precision-window integrability and the exact upper-mark
Fubini identity for the actual scaled interpolated momentum row. -/
namespace ColdStartV13.VisitInterpolatedMomentumMatrix

open Real MeasureTheory ProbabilityTheory Set Finset WithLp InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGaussianFibreClock ColdStartV13.VisitClockPayoffFubini ColdStartV13.VisitClockMatrixTest
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.VisitInterpolatedMomentumPotential ColdStartV13.VisitInterpolatedMomentumPrice
open ColdStartV13.VisitGainFamilyPotential ColdStartV13.VisitParametricGaussianHessian
open ColdStartV13.VisitMomentumPair ColdStartV13.VisitPhysicalMomentumMatrix
open ColdStartV13.OUGradientBudget ColdStartV13.HeatTail
open scoped RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Γ" => (stdGaussian (V I))

theorem scaledGain_measurable (κ h : ℝ) : Measurable (scaledGain κ h) := by
  unfold scaledGain
  fun_prop

theorem scaledStd_measurable (κ h : ℝ) : Measurable (scaledStd κ h) := by
  unfold scaledStd scaledNoise
  exact continuous_sqrt.measurable.comp (measurable_const.sub ((scaledGain_measurable κ h).pow_const 2))

def interpolatedClockKernel (μ : Measure (V I)) (χ : ℝ → ℝ) (κ h v : ℝ)
    (q : ℝ×(V I×V I)) : Mat I :=
  χ q.1 • fibreQ (normalizedPrior μ κ h) (scaledGain κ h) (scaledStd κ h)
    (q.1,physicalMatrixObserver 0 v q)

theorem interpolatedClockKernel_measurable (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (κ h v : ℝ) :
    Measurable (interpolatedClockKernel μ χ κ h v) :=
  (hχ.comp measurable_fst).smul ((fibreQ_measurable (normalizedPrior μ κ h)
    (scaledGain_measurable κ h) (scaledStd_measurable κ h)).comp
      (measurable_fst.prodMk (physicalMatrixObserver_measurable 0 v)))

set_option maxHeartbeats 180000 in
theorem interpolatedClockKernel_integrable (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {κ h a u v : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 128/127)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (ha : 10 ≤ a) (_hu : a ≤ u) (huv : u < v)
    (hWin : h*(v+2) ≤ 3/2) :
    Integrable (interpolatedClockKernel μ χ κ h v)
      ((volume.restrict (Icc a u)).prod ((interpolatedLaw μ κ h v).prod Γ)) := by
  let η := normalizedPrior μ κ h
  let ν := interpolatedLaw μ κ h v
  refine fibreQ_clock_integrable η ν (volume.restrict (Icc a u)) (scaledGain_measurable κ h)
    (scaledStd_measurable κ h) (physicalMatrixObserver 0 v) (physicalMatrixObserver_measurable 0 v)
    (C:=1+2*v) ?_ χ hχ hB
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  have hpa : 10 ≤ p := ha.trans hp.1
  have hpv : p ≤ v := hp.2.trans huv.le
  have hW : h*(p+2) ≤ 3/2 := (mul_le_mul_of_nonneg_left (by linarith) hh).trans hWin
  have hV := scaled_noise_positive hκ hκ₁ hh hh₁ hpa hW
  have hSq : (scaledStd κ h p)^2 = scaledNoise κ h p := sq_sqrt hV.le
  refine ⟨sqrt_pos.mpr hV,?_,?_⟩
  · rw [hSq]
    exact (scaled_gain_bounds hκ hκ₁ hh hh₁ hpa hW).2.2.2.trans (by linarith)
  · change (ν.prod Γ).map (observedPair (VisitMomentumClock.ouPrecisionClock 0 v p)) =
      heatLaw (VisitParametricGaussianHessian.gainPrior η (scaledGain κ h) p) ((scaledStd κ h p)^2)
    rw [←interpolated_lower_law_observedPair μ hκ hκ₁ hh hh₁ hpa hpv hWin,
      interpolated_law_eq_gainLaw μ hκ hpa,gainLaw_eq_heatLaw,hSq]
    rfl

def interpolatedClockT (μ : Measure (V I)) (χ : ℝ → ℝ) (κ h a u v : ℝ) (x : V I) : Mat I :=
  upperAverage (volume.restrict (Icc a u)) Γ (interpolatedClockKernel μ χ κ h v) x

theorem interpolatedClockT_measurable (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (κ h a u v : ℝ) :
    Measurable (interpolatedClockT μ χ κ h a u v) :=
  upperAverage_measurable _ _ _ (interpolatedClockKernel_measurable μ hχ κ h v)

variable [DecidableEq I]

def interpolatedMomentumPayoff (μ : Measure (V I)) (f : V I → Mat I) (κ h v p : ℝ) : ℝ :=
  ∫ z : V I×V I, momentumPair (interpolatedPotential μ κ h p)
    (physicalMatrixObserver 0 v (p,z)) (f z.1) ∂((interpolatedLaw μ κ h v).prod Γ)

set_option maxHeartbeats 230000 in
theorem interpolatedClockT_pairing (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {κ h a u v : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 128/127)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10) (ha : 10 ≤ a) (hu : a ≤ u) (huv : u < v)
    (hWin : h*(v+2) ≤ 3/2)
    {f : V I → Mat I} (hf : StronglyMeasurable f) {C : ℝ} (hF : ∀ x, ‖f x‖ ≤ C) :
    IntegrableOn (interpolatedMomentumPayoff μ f κ h v) (Icc a u) ∧
    (∫ x, markFunctional (f x) (interpolatedClockT μ χ κ h a u v x) ∂interpolatedLaw μ κ h v) =
      ∫ p in Icc a u, χ p*interpolatedMomentumPayoff μ f κ h v p := by
  let ν := interpolatedLaw μ κ h v
  let ρ := (volume : Measure ℝ).restrict (Icc a u)
  let B := fun x => markFunctional (f x)
  have hb : StronglyMeasurable B := markFunctional_continuous.comp_stronglyMeasurable hf
  have hc (x : V I) : ‖B x‖ ≤ (Fintype.card I:ℝ)^2*C :=
    (markFunctional_norm (f x)).trans (mul_le_mul_of_nonneg_left (hF x) (sq_nonneg _))
  have hEvery (p : ℝ) (hp : p ∈ Icc a u) (z : V I×V I) (w : ℝ → ℝ) :
      B z.1 (interpolatedClockKernel μ w κ h v (p,z)) =
        w p*momentumPair (interpolatedPotential μ κ h p) (physicalMatrixObserver 0 v (p,z)) (f z.1) := by
    have hpv : p ≤ v := hp.2.trans huv.le
    have hW : h*(p+2) ≤ 3/2 := (mul_le_mul_of_nonneg_left (by linarith) hh).trans hWin
    change markFunctional (f z.1) (w p • fibreQ (normalizedPrior μ κ h)
      (scaledGain κ h) (scaledStd κ h) (p,physicalMatrixObserver 0 v (p,z))) = _
    rw [map_smul,smul_eq_mul,interpolated_fibreQ_actual μ hκ hκ₁ hh hh₁ (ha.trans hp.1) hW,
      markFunctional_apply]
    rfl
  constructor
  · have hI := interpolatedClockKernel_integrable μ (χ:=fun _ => 1) measurable_const
      (fun _ => ⟨zero_le_one,le_rfl⟩) hκ hκ₁ hh hh₁ ha hu huv hWin
    refine ((upperAverage_payoff ρ ν Γ _ hI B hb hc).1).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    unfold interpolatedMomentumPayoff
    apply integral_congr_ae
    exact ae_of_all _ fun z => (hEvery p hp z (fun _ => 1)).trans (one_mul _)
  · have hI := interpolatedClockKernel_integrable μ hχ hB hκ hκ₁ hh hh₁ ha hu huv hWin
    change (∫ x, B x (upperAverage ρ Γ (interpolatedClockKernel μ χ κ h v) x) ∂ν) = _
    rw [(upperAverage_payoff ρ ν Γ _ hI B hb hc).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    unfold interpolatedMomentumPayoff
    rw [←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => hEvery p hp z χ)

end
end ColdStartV13.VisitInterpolatedMomentumMatrix

open ColdStartV13.VisitInterpolatedMomentumMatrix
#print axioms interpolatedClockKernel_integrable
#print axioms interpolatedClockT_pairing
