import ColdStartV13.VisitObservedPhaseSecond
import ColdStartV13.VisitActualRawGaussianBounds
namespace ColdStartV13.VisitActualRawSecond
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitAmbientGaussianBounds ColdStartV13.VisitObservedPhaseTwoSided
open ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitActualMovingGainLikelihood
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSpareRead ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.RelativeDeBruijn
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal
open ColdStartV13.VisitObservedPhaseSecond ColdStartV13.VisitDensityRatioCalculus
noncomputable section
set_option maxHeartbeats 1300000

theorem actual_native_raw_second_ratio {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (history : ℕ → ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1 ≤ grid)
    (g₁ g₂ : ℝ) (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1) {p : ℝ} (hp : 10 ≤ p) :
    let m := (paddedRows grid H nw g₁ g₂).length+1
    ∃ f : State d m → ℝ, rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p =
      densityLaw (vol d m) f ∧ RatioTwo f := by
  intro m
  let μ := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let β := precisionGain p
  obtain ⟨hb,_,hβ₁⟩ := precisionGain_bounds hp
  have hβL : 0 ≤ β := hb.le
  have hβU : β ≤ 1 := (sq_le_sq₀ hb.le (by norm_num : 0 ≤ (1:ℝ))).1 (by simpa using hβ₁)
  have hs := actual_observed_second_ratio F depth hξ history jstep hβL hβU
  obtain ⟨z,hLaw,hRatio⟩ :
      ∃ z : Joint (Space d) → ℝ,
        (momentumObservedLaw μ β (√(1-β^2))).map (WithLp.toLp 2) = densityLaw volume z ∧ RatioTwo z :=
    ⟨_,hs⟩
  have hC := hRatio.smooth
  have hP := hRatio.pos
  let n := (paddedRows grid H nw g₁ g₂).length
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let Q := lift (d:=d) (observedColumn (spareCompletion η) (Fin.last n) β)
  have hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ (Space d) :=
    actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  let Lr : State d m →L[ℝ] Joint (Space d) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).prod (Q.adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))
  let g := fun x : State d m => z (Lr x)/stdDensity (Lr x)
  have hRC : ContDiff ℝ 2 g := (hC.comp Lr.contDiff).div (stdDensity_contDiff.comp Lr.contDiff)
    (fun y => (stdDensity_pos (Lr y)).ne')
  have hRP : ∀ x, 0 < g x := fun y => div_pos (hP _) (stdDensity_pos _)
  have hR : rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p =
      densityLaw ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace m d))) g :=
    native_likelihood_from_retained μ H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp z
      hC.continuous.measurable hLaw
  obtain ⟨hDen,_,_⟩ := fixed_ambient_density g hRC hRP
  refine ⟨_,hR.trans hDen,?_⟩
  obtain ⟨c,hc,hEq⟩ := ambient_factor Q hQ z
  let J := Joint (Space d)
  let E := Complement Q
  have hPair : RatioTwo (pairDensity (E:=E) z) :=
    (hRatio.comp_linear (ContinuousLinearMap.fst ℝ J E)).prod
    ((std_ratio_two (E:=E)).comp_linear (ContinuousLinearMap.snd ℝ J E))
  have hFull := (RatioTwo.const _ hc).prod
    (hPair.comp_linear (coordinates Q hQ).toContinuousLinearMap)
  convert hFull using 1
  exact funext hEq


#print axioms actual_native_raw_second_ratio
end
end ColdStartV13.VisitActualRawSecond
