import ColdStartV13.VisitPostChartRawFourth
namespace ColdStartV13.VisitPostChartTaggedFourth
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
noncomputable section
set_option maxHeartbeats 1100000

def tagCap (n d : ℕ) (ξ : ℝ) := 16*(sourceCap d ξ+(n*d:ℝ)^2*scalarGaussianFourth)
theorem gaussian (n d : ℕ) : (∫⁻ y : ArraySpace n d, ENNReal.ofReal (‖y‖^4) ∂stdGaussian (ArraySpace n d)) ≤
    ENNReal.ofReal ((n*d:ℝ)^2*scalarGaussianFourth) := by
  have h : MemLp (id : ArraySpace n d→ArraySpace n d) 4 (stdGaussian _) := IsGaussian.memLp_id _ _ (by norm_num)
  have hi : Integrable (fun y : ArraySpace n d=>‖y‖^4) (stdGaussian _) := h.integrable_norm_pow (p:=4) (by norm_num)
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _=>by positivity))]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using (stdGaussian_fourth_dim_bound (I:=Fin n×Fin d))
theorem native {grid rows d : ℕ} [Nontrivial (Space d)] {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ}
    (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hi : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) :
    let n := (paddedRows grid H nw g₁ g₂).length+1
    let μ := inputLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ
    ∃ f : State d n→ℝ, μ=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ (∀x,0<f x) ∧
      fourth μ f≤ENNReal.ofReal (tagCap n d ξ) := by
  intro n μ
  let ν := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure ν := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let tags := actualMixedTags H time g₁ g₂ paths
  let Q := lift (d:=d) (spareCompletion η)
  obtain ⟨_,hC,hp,hJ,hM⟩ := VisitPostChartActualPhaseFourth.native F depth hξ history jstep
  have hs := taggedArray_standard (d:=d) tags (actualMixedTags_injective H time g₁ g₂ paths hi)
  have hQ := reduced_complement_complete (d:=d) _ _ (paddedCoeff_mass _ _ _ hg _ _) hζ₀ hζ₁
  obtain ⟨hr,hd,hpos,hF⟩ := VisitPostChartRawFourth.mem ν (baseMeasure d) (taggedArray tags) (taggedArray_measurable tags) hs Q hQ _ hp hC hJ
  refine ⟨_,hr,hd,hpos,hF.trans ?_⟩
  have hZ := gaussian n d
  have hsc : 0 ≤ sourceCap d ξ := by unfold sourceCap; exact mul_nonneg (by positivity) (integral_nonneg (fun _=>by positivity))
  have hc : 0 ≤ scalarGaussianFourth := integral_nonneg fun _=>by positivity
  unfold tagCap
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16),ENNReal.ofReal_add hsc (mul_nonneg (sq_nonneg _) hc),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (add_le_add hM hZ) _
end
end ColdStartV13.VisitPostChartTaggedFourth
#print axioms ColdStartV13.VisitPostChartTaggedFourth.native

