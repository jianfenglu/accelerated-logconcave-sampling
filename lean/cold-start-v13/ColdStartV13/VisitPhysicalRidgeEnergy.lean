import ColdStartV13.VisitBorelDerivativeEnergy
import ColdStartV13.VisitSpectralClockBudget

/-! Joint Borel regularized ridge energy at the actual physical precision.
A positive clamp is invisible on the separated lower window. -/
namespace ColdStartV13.VisitPhysicalRidgeEnergy
open Real MeasureTheory ProbabilityTheory Set Filter
open ColdStartV13.VisitBorelDerivativeEnergy ColdStartV13.VisitSpectralClockBudget
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitMatrixPosterior ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.OUIntegratedMark ColdStartV13.OUJointMark ColdStartV13.OUGradientBudget
open scoped ENNReal
open private continuous_clock clock_pos from ColdStartV13.OUIntegratedMark
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))

theorem ouPrecisionClock_measurable (c v : ℝ) : Measurable (ouPrecisionClock c v) := by
  unfold ouPrecisionClock spareLogGain spareVariance
  exact measurable_const.sub (Real.measurable_log.comp
    ((Real.continuous_sqrt.measurable.comp (by fun_prop)).div_const _))

theorem clamped_spatial_root_continuous (μ : Measure (Vec I)) [IsProbabilityMeasure μ]
    (f : Vec I → Mat I) (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    Continuous (fun z : ℝ×Vec I => rootCoordinates η (ouMark μ f (max z.1 s) z.2)) := by
  refine continuous_iff_continuousAt.mpr (fun z => ?_)
  let w := fun q : ℝ×Vec I => (clock (max q.1 s),exp (max q.1 s) • q.2)
  have hW : Continuous w := (continuous_clock.comp (continuous_fst.max continuous_const)).prodMk
    ((Real.continuous_exp.comp (continuous_fst.max continuous_const)).smul continuous_snd)
  have hPos : 0 < (w z).1 := clock_pos (hs.trans_le (le_max_right _ _))
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hB)
  have hM := (heatMark_differentiableAt hi (z:=w z) hPos).continuousAt
  have hP := (heat_mark_psd_contraction μ f hf hB hPSD hPos (w z).2).1
  change ContinuousAt (fun q : ℝ×Vec I => rootCoordinates η (heatMark μ f (w q))) z
  exact ContinuousAt.comp' (f:= fun q : ℝ×Vec I => heatMark μ f (w q))
    (rootCoordinates_differentiableAt hη _ hP.1 (fun x => (hP.2 x).1)).continuousAt
    (hM.comp hW.continuousAt)

theorem clamped_ridge_energy_measurable (μ : Measure (Vec I)) [IsProbabilityMeasure μ]
    (f : Vec I → Mat I) (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    Measurable (fun t => regularizedOUintegrand μ f η (max t s)) := by
  let G := fun (t : ℝ) (x : Vec I) => rootCoordinates η (ouMark μ f (max t s) x)
  let Y := fun z : ℝ×(Vec I×Vec I) => observedPair (max z.1 s) z.2
  have hG : Continuous (Function.uncurry G) := clamped_spatial_root_continuous μ f hf hB hPSD hη hs
  have hY : Continuous Y := by
    unfold Y observedPair
    exact (Real.continuous_exp.comp (continuous_fst.max continuous_const).neg).smul
      ((continuous_fst.comp continuous_snd).add
        ((Real.continuous_sqrt.comp (continuous_clock.comp (continuous_fst.max continuous_const))).smul
          (continuous_snd.comp continuous_snd)))
  exact derivativeEnergyAt_measurable G hG Y hY.measurable (μ.prod (stdGaussian (Vec I)))

theorem actual_ridge_price_aemeasurable (μ : Measure (Vec I)) [IsProbabilityMeasure μ]
    (f : Vec I → Mat I) (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {η : ℝ} (hη : 0 < η)
    {c v a u : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a) (hu : a ≤ u) (huv : u < v) :
    AEMeasurable (fun p => regularizedOUintegrand μ f η (ouPrecisionClock c v p))
      (volume.restrict (Icc a u)) := by
  let s := ouPrecisionClock c v u
  have hs : 0 < s := clock_image_positive hc₀ hc₁ ha hu huv ⟨u,⟨hu,le_rfl⟩,rfl⟩
  have hM := (clamped_ridge_energy_measurable μ f hf hB hPSD hη hs).comp (ouPrecisionClock_measurable c v)
  refine hM.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  change regularizedOUintegrand μ f η (max (ouPrecisionClock c v p) s) = _
  rw [max_eq_left (clock_antitone_on hc₀ hc₁ ha hp ⟨hu,le_rfl⟩ hp.2)]

end
end ColdStartV13.VisitPhysicalRidgeEnergy
