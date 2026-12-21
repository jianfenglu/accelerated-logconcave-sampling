import ColdStartV13.VisitUniformGainTail
import ColdStartV13.VisitActualGainAdjoint
import ColdStartV13.VisitObservedPhaseSecond
namespace ColdStartV13.VisitActualUniformGainTail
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
open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitNativeGainReadJet
open ColdStartV13.VisitMovingGainScore ColdStartV13.VisitMovingGainMoment
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitActualArrayEnvelope
open scoped ENNReal


open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitActualGainDerivative
open ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence
noncomputable section
set_option maxHeartbeats 1000000

open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus ColdStartV13.VisitPricedObservedScore
open ColdStartV13.VisitRawLogPrice ColdStartV13.VisitActualRawSecond ColdStartV13.VisitRawScoreGainVelocity
open ColdStartV13.VisitPricedGainFlux ColdStartV13.VisitGainDivergenceCancellation ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitNativeObservedMoment


open ColdStartV13.VisitObservedPhaseSecond ColdStartV13.VisitObservedPhaseTwoSided ColdStartV13.VisitUniformGainTail
/-- The true retained likelihood, its first two logarithmic jets, and an
integrable Gaussian envelope simultaneously for every allowed gain setting.
The constants precede ζ, clock index, and the actual tags/path selections. -/
theorem actual_uniform {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep : ℕ) {p : ℝ} (hp : 10 ≤ p) :
    ∃ k : Joint (Space d) → ℝ, ContDiff ℝ 2 k ∧ (∀ z, 0<k z) ∧
      Jet (fderiv ℝ (Real.log ∘ k)) ∧
    ∀ (H nw : ℕ) (_hgrid : 1≤grid) (g₁ g₂ : ℝ),
      ∃ K a : ℝ, 0<K ∧ 0<a ∧
      ∀ (time : ℕ) (paths : Fin nw → List (Edge grid)) (_hpaths : Function.Injective paths)
        (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
        (_hz : ∀ i, 0 ≤ ζ i ∧ ζ i ≤ 1),
      let n := (paddedRows grid H nw g₁ g₂).length
      let f := raw k (col H nw g₁ g₂ ζ p)
      rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p = densityLaw (vol d (n+1)) f ∧
      ∀ x,f x ≤ K*Real.exp (-a*‖x‖^2) := by
  let μ := phaseLaw F depth ξ history (jstep+1)
  let β := precisionGain p
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨hb,_,hβ₁⟩ := precisionGain_bounds hp
  have hβL : 0 ≤ β := hb.le
  have hβU : β ≤ 1 := (sq_le_sq₀ hb.le (by norm_num : 0 ≤ (1:ℝ))).1 (by simpa using hβ₁)
  obtain ⟨f,hlaw,hR,C,c,hC,hc,hupper⟩ : ∃ f : Joint (Space d)→ℝ,
      (momentumObservedLaw μ β (√(1-β^2))).map (WithLp.toLp 2)=densityLaw volume f ∧ RatioTwo f ∧
      ∃ C c : ℝ,0<C ∧ 0<c ∧ ∀ x,f x≤C*Real.exp (-c*‖x‖^2) := by
    have hR := actual_observed_second_ratio F depth hξ history jstep hβL hβU
    obtain ⟨C,c,_,_,hC,hc,_,_,hup,_⟩ := (actual_observed_two_sided F depth hξ history jstep hβL hβU).2.2.2.2
    exact ⟨_,hR.1,hR.2,C,c,hC,hc,hup⟩
  let k := fun y=>f y/stdDensity y
  have hk : ContDiff ℝ 2 k := hR.smooth.div stdDensity_contDiff (fun z=>(stdDensity_pos z).ne')
  have hpk : ∀ z,0<k z := fun z=>div_pos (hR.pos z) (stdDensity_pos z)
  have hs := relative_jet f stdDensity (hR.smooth.differentiable (by norm_num))
    (std_ratio_two.smooth.differentiable (by norm_num)) hR.pos stdDensity_pos
    (ratio_jet hR) (ratio_jet std_ratio_two)
  refine ⟨k,hk,hpk,hs,?_⟩
  intro H nw hg g₁ g₂
  let n := (paddedRows grid H nw g₁ g₂).length
  obtain ⟨K,a,hK,ha,hgauss⟩ := uniform_tail (E:=ArraySpace (n+1) d) f hC hc hupper
  refine ⟨K,a,hK,ha,?_⟩
  intro time paths hpaths ζ hz _ _
  let b := col H nw g₁ g₂ ζ p
  have hQ := actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ (fun i=>(hz i).1) (fun i=>(hz i).2) hp
  have hr := native_likelihood_from_retained μ H nw time hg g₁ g₂ paths hpaths ζ (fun i=>(hz i).1)
    (fun i=>(hz i).2) hp f hR.smooth.continuous.measurable hlaw
  refine ⟨hr.trans (fixed_ambient_density (fun x=>k (readL b x)) (hk.comp (readL b).contDiff) (fun x=>hpk _)).1,?_⟩
  exact hgauss (lift b) hQ
end
end ColdStartV13.VisitActualUniformGainTail
#print axioms ColdStartV13.VisitActualUniformGainTail.actual_uniform
