import ColdStartV13.VisitPostChartObservedPhase
import ColdStartV13.VisitPostChartTaggedFourth
namespace ColdStartV13.VisitPostChartPhysicalRaw
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitRawFullDensity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalUnitSource
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitPostChartFourthTransport
open ColdStartV13.VisitPostChartActualPhaseFourth ColdStartV13.VisitActualSourceScoreFourth
open ColdStartV13.KineticSourcePhaseClock ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitRefreshedJointDensity
open scoped ENNReal
open ColdStartV13.VisitActualMixedArrayDensity ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitPostChartObservedPhase
open ColdStartV13.VisitPostChartWhitening ColdStartV13.VisitPostChartTaggedFourth ColdStartV13.VisitPostChartRawFourth
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
set_option maxHeartbeats 1400000
def rawCap (d n:ℕ) (ξ:ℝ) := 16*(phaseCap d ξ+(n*d:ℝ)^2*scalarGaussianFourth)
theorem native {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ}
    (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hi : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p:ℝ} (hp:10≤p) :
    let n := (paddedRows grid H nw g₁ g₂).length+1

    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    ∃g:State d n→ℝ, μ=densityLaw (vol d n) g ∧ ContDiff ℝ 2 g ∧ (∀z,0<g z) ∧
      fourth μ g≤ENNReal.ofReal (rawCap d n ξ) := by
  intro n μ
  let X:=Space d
  let Y:=ArraySpace n d
  let β:=precisionGain p
  let ν:=phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure ν := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨hb,_,hβ₁⟩ := precisionGain_bounds hp
  have hβ0 : 0≤β := hb.le
  have hβU : β≤1 := (sq_le_sq₀ hb.le (by norm_num : 0≤(1:ℝ))).1 (by simpa using hβ₁)
  let P:=momentumObservedLaw ν β (Real.sqrt (1-β^2))
  have ho : Measurable (observeMomentum (E:=X) β (Real.sqrt (1-β^2))) := by unfold observeMomentum;fun_prop
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).2 inferInstance
  let e:=spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ)
  let Q:=lift (d:=d) (observedColumn e (Fin.last _) β)
  have hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X := actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  obtain ⟨f,hC,hpos,hP,h4⟩ := VisitPostChartObservedPhase.actual F depth hξ history jstep hβ0 hβU
  let fJ:=f ∘ (@WithLp.ofLp 2 (X×X))
  have hJ : ContDiff ℝ 2 fJ := hC.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).contDiff
  have hl := native_likelihood_from_retained ν H nw time hg g₁ g₂ paths hi ζ hζ₀ hζ₁ hp fJ hJ.continuous.measurable hP
  have hU := unit_law P (stdGaussian Y) id measurable_id (show HasLaw (id:Y→Y) (stdGaussian Y) (stdGaussian Y) from ⟨by fun_prop,Measure.map_id⟩) Q hQ fJ hJ hP
  have hsame : μ=(P.prod (stdGaussian Y)).map (fill Q id) := hl.trans hU.symm
  obtain ⟨hD,hS,hpositive,hM⟩ := VisitPostChartRawFourth.mem P (stdGaussian Y) id measurable_id (show HasLaw (id:Y→Y) (stdGaussian Y) (stdGaussian Y) from ⟨by fun_prop,Measure.map_id⟩) Q hQ f hpos hC hP
  rw [hsame]
  refine ⟨_,hD,hS,hpositive,hM.trans ?_⟩
  have hph : 0≤phaseCap d ξ := mul_nonneg (pow_nonneg (cap_pos hξ) _) (mul_nonneg (by positivity) scalarGaussianFourth_nonneg)
  have hz := gaussian n d
  unfold rawCap
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16),ENNReal.ofReal_add hph (mul_nonneg (sq_nonneg _) scalarGaussianFourth_nonneg),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (add_le_add h4 hz) _
end
end ColdStartV13.VisitPostChartPhysicalRaw
#print axioms ColdStartV13.VisitPostChartPhysicalRaw.native

