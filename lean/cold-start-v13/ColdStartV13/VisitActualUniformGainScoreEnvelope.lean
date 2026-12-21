import ColdStartV13.VisitActualMovingGainLikelihood
import ColdStartV13.VisitGainScoreEnvelope
namespace ColdStartV13.VisitActualMovingGainLikelihood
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
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitActualMixedArrayDensity
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1500000

/-- One positive C² retained likelihood works at *every* admissible reduction
row, cutoff, and tag schedule; its choice precedes all gain data. -/
theorem actual_uniform_gain_score_envelope {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep : ℕ) {p : ℝ} (hp : 10 ≤ p) :
    ∃ k : Joint (Space d) → ℝ, ContDiff ℝ 2 k ∧ (∀ y,0 < k y) ∧
      (∃ B > (0:ℝ), ∀ y, ‖fderiv ℝ (fun x => Real.log (k x)) y‖ ≤ B*(1+‖y‖)) ∧
      (momentumObservedLaw (phaseLaw F depth ξ history (jstep+1)) (precisionGain p)
          (√(1-(precisionGain p)^2))).map (WithLp.toLp 2) = densityLaw (stdGaussian _) k ∧
      ∀ (H nw time : ℕ) (_hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
        (paths : Fin nw → List (Edge grid)) (_hpaths : Function.Injective paths)
        (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
        (_hζ₀ : ∀ i, 0 ≤ ζ i) (_hζ₁ : ∀ i, ζ i ≤ 1),
    let ρ := (phaseLaw F depth ξ history (jstep+1)).map (Prod.swap : Space d×Space d → Space d×Space d)
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q₁ := lift (d:=d) e
    let Q := lift (d:=d) (observedColumn e j β)
    let G := stdGaussian (Space d)
    let raw := fun z : (Space d×Space d)×(Realization d×Space d) =>
      let y := attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1
        (taggedArray tags z.2.1,z.2.2)
      (z.1.2,y)
    let mraw := (ρ.prod ((baseMeasure d).prod G)).map raw
    mraw = densityLaw ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace (n+1) d)))
      (fun z => k (WithLp.toLp 2 (z.1,Q.adjoint z.2))) := by
  let μ := phaseLaw F depth ξ history (jstep+1)
  let β := precisionGain p
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨hb,_,hβ₁⟩ := precisionGain_bounds hp
  have hβL : 0 ≤ β := hb.le
  have hβU : β ≤ 1 := (sq_le_sq₀ hb.le (by norm_num : 0 ≤ (1:ℝ))).1 (by simpa using hβ₁)
  obtain ⟨h₁,h₂,h₃,C,hC,hGrowth⟩ := actual_observed_phase_density_envelope F depth hξ history jstep hβL hβU
  obtain ⟨f,hLaw,hDiff,hPos,hbds⟩ : ∃ f : Joint (Space d)→ℝ,
      (momentumObservedLaw μ β (√(1-β^2))).map (WithLp.toLp 2) = densityLaw volume f ∧
      ContDiff ℝ 2 f ∧ (∀ z,0 < f z) ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ C*(1+‖x‖)*f x) := ⟨_,h₁,h₂,h₃,hGrowth⟩
  refine ⟨fun z => f z/stdDensity z, hDiff.div stdDensity_contDiff (fun z => (stdDensity_pos z).ne'),
    fun z => div_pos (hPos z) (stdDensity_pos z),⟨C+1,by linarith,VisitGainScoreEnvelope.retained_relative_score_bound f hDiff hPos C hbds⟩,?_,?_⟩
  · exact hLaw.trans (volume_relative_gaussian _ hDiff.continuous.measurable)
  · intro H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁
    exact native_likelihood_from_retained μ H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp f hDiff.continuous.measurable hLaw
end
end ColdStartV13.VisitActualMovingGainLikelihood
#print axioms ColdStartV13.VisitActualMovingGainLikelihood.actual_uniform_gain_score_envelope