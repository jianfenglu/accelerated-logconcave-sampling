import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitMovingGainMoment
namespace ColdStartV13.VisitNativeObservedMoment
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitActualMixedArrayDensity
open scoped ENNReal


open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitRawFullDensity

open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitMovingGainMoment
open ColdStartV13.ExponentialSquareMoment
noncomputable section
set_option maxHeartbeats 1000000
theorem actual_raw_moment {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1 ≤ grid) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1) {p : ℝ} (hp : 10 ≤ p) :
    HasMoment (rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p) := by
  let μ := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨k,hk,_,hLaw,hAll⟩ := actual_uniform_gain_likelihood (grid:=grid) F depth hξ history jstep hp
  obtain ⟨hP,hM⟩ := observed_law_hasMoment μ (phaseLaw_hasMoment F depth ξ history (jstep+1)).2 (precisionGain p) (√(1-(precisionGain p)^2))
  let : IsProbabilityMeasure (densityLaw (stdGaussian (Joint (Space d))) k) := hLaw ▸ hP
  have hMk : HasMoment (densityLaw (stdGaussian (Joint (Space d))) k) := hLaw ▸ hM
  let n := (paddedRows grid H nw g₁ g₂).length
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let Q := lift (d:=d) (observedColumn (spareCompletion η) (Fin.last n) (precisionGain p))
  have hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ (Space d) :=
    actual_mixed_observed_isometry H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  have hRaw := hAll H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
  change rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p =
    densityLaw ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace (n+1) d)))
      (fun z => k (WithLp.toLp 2 (z.1,Q.adjoint z.2))) at hRaw
  rw [hRaw]
  exact raw_hasMoment Q hQ k hk.continuous.measurable hMk

theorem map_reindex_moment {d n m : ℕ} (hh : n=m) {μ : Measure (State d n)} (hm : HasMoment μ)
    {C : State d m → State d m} {L : NNReal} (hC : LipschitzWith L C) :
    HasMoment ((reindex hh μ).map C) := by
  subst m
  exact map_lipschitz hC hm

theorem finite_of_moment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} (h : HasMoment μ) : IsFiniteMeasure μ := by
  obtain ⟨a,ha,hA⟩ := h
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ)≠0)).mp
  exact hA.mono' aestronglyMeasurable_const (ae_of_all _ fun y => by
    rw [norm_one]
    exact Real.one_le_exp (mul_nonneg ha.le (sq_nonneg ‖y‖)))
end
end ColdStartV13.VisitNativeObservedMoment
#print axioms ColdStartV13.VisitNativeObservedMoment.actual_raw_moment
#print axioms ColdStartV13.VisitNativeObservedMoment.map_reindex_moment
#print axioms ColdStartV13.VisitNativeObservedMoment.finite_of_moment
