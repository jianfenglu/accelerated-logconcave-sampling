import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitGainTimePairRawDensity
import ColdStartV13.VisitActualRawSecond
import ColdStartV13.VisitNativeObservedMoment

/-! At each genuine finite precision the same old likelihood
determines the exact original padded raw density, its RatioTwo,
the real normalized observed column and the actual raw moment.
Nothing is selected after fixing the old likelihood. -/
namespace ColdStartV13.V0808OriginalRawSlice
open Set Filter MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitComplementDensity (stdGaussian_eq_densityLaw stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.VisitDensityRatioCalculus (RatioTwo)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
noncomputable section
variable {d rows grid : ℕ} {q L : ℝ}
local notation "X" => Space d

private theorem phase_unique (f g : Joint X→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfP : ∀y,0≤f y) (hgP : ∀y,0≤g y)
    (h : densityLaw (stdGaussian (Joint X)) f=densityLaw (stdGaussian (Joint X)) g) :
    f=g := by
  let γ := stdGaussian (Joint X)
  have hOpen : γ.IsOpenPosMeasure := by
    unfold γ
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    have hM : Measurable (fun y : Joint X=>ENNReal.ofReal (stdDensity y)) :=
      (stdDensity_contDiff (E:=Joint X)).continuous.measurable.ennreal_ofReal
    have hP : ∀ᵐ y : Joint X ∂(volume : Measure (Joint X)),ENNReal.ofReal (stdDensity y)≠0 :=
      ae_of_all _ (fun y=>(ENNReal.ofReal_pos.mpr (stdDensity_pos y)).ne')
    exact (withDensity_absolutelyContinuous' hM.aemeasurable hP).isOpenPosMeasure
  let : γ.IsOpenPosMeasure := hOpen
  have hEq := (withDensity_eq_iff_of_sigmaFinite (μ:=γ)
    hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).mp h
  apply Measure.eq_of_ae_eq (μ:=γ) _ hf hg
  filter_upwards [hEq] with y hy
  have he := congrArg ENNReal.toReal hy
  simpa only [ENNReal.toReal_ofReal (hfP y),ENNReal.toReal_ofReal (hgP y)] using he

theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (hkLaw : (momentumObservedLaw (phaseLaw F depth ξ history (jstep+1))
      (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) k) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion η) (Fin.last n) (precisionGain p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    μ=densityLaw (vol d (n+1)) (raw k b) ∧ RatioTwo (raw k b) ∧ HasMoment μ ∧
      (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X := by
  intro n η b μ
  obtain ⟨k',hk',hk'P,hk'Law,hk'Raw,hU⟩ := VisitGainTimePairRawDensity.actual F depth hξ history jstep
    H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hEq := phase_unique k' k hk'.continuous hk.continuous
    (fun y=>(hk'P y).le) (fun y=>(hkP y).le) (hk'Law.symm.trans hkLaw)
  subst k'
  obtain ⟨ρ,hρ,hRatio⟩ := VisitActualRawSecond.actual_native_raw_second_ratio F depth hξ history jstep
    H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hρEq : ρ=raw k b := hU ρ hρ hRatio
  refine ⟨hk'Raw,hρEq ▸ hRatio,?_,?_⟩
  · exact VisitNativeObservedMoment.actual_raw_moment F depth hξ history jstep
      H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  · exact VisitActualMixedArrayDensity.actual_mixed_observed_isometry H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp

end
end ColdStartV13.V0808OriginalRawSlice

#assert_standard_axioms ColdStartV13.V0808OriginalRawSlice.actual
#print axioms ColdStartV13.V0808OriginalRawSlice.actual
