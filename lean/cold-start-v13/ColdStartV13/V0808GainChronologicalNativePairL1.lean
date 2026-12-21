import ColdStartV13.V0808GainPairedSignedMoment
import ColdStartV13.V0808StarCompactGainInputs
import ColdStartV13.V0808GainStarZeroAnchorInputs
import ColdStartV13.VisitStackOriginalWeightedScore
import ColdStartV13.V0808PaidGainHessian
import ColdStartV13.StandardAxiomAudit

/-! Absolute state integrability of a signed native pairing. This is
used before subtracting the two actual observed laws at zero reduction;
it does not assert a numerical bound on the signed gain. -/
namespace ColdStartV13.V0808GainChronologicalNativePairL1
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed wide measurable_take)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open V0808PaidGainHessian (prior prior_probability)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonMomentStep (beforeNoiseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open V0808CanonicalOldLikelihood (canonical)
open VisitSparePhysical (precisionGain)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitNativeTranslatedReference (ref)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitStackOriginalWeightedScore (dx)
open VisitJetPolyPrice (Jet)
open VisitRawLogPrice (ratio_jet)
open VisitTestedScorePrice (reference_ratio relative_jet)
open VisitPricedObservedScore (priced_observed_score)
open VisitDensityRatioCalculus (RatioTwo)
open VisitTameIntegrand (Tame)
open private tame_inner from ColdStartV13.V0808GainPairedSignedMoment
open scoped RealInnerProductSpace
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (ClockScheduledHstarPrice.Data.p C) h) d
local notation "S" C:max => State d (M (ClockScheduledHstarPrice.Data.p C) h)
set_option maxHeartbeats 1350000

theorem actual (C : Data d) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p (h+1)) {s v r : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v)
    (hr : 0<r) (E : S C≃S C) (hE : PricedThird E) (hP : Priced E.symm)
    (hI : ContDiff ℝ 3 E.symm) (D : A C→L[ℝ]X) :
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ v
    let b := column ζ s v
    let L := fun y=>Real.log (obs E (raw k b) y/ref (prior C) r D y)
    Continuous (fun y=>dx (fderiv ℝ L y)) ∧ Continuous (observedMark k v b E) ∧
    Integrable (fun y=>⟪dx (fderiv ℝ L y),observedMark k v b E y⟫_ℝ) (observed Λ ζ s v rfl E) := by
  intro Λ ℓ P k b L
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  let : IsProbabilityMeasure (prior C) := prior_probability C
  obtain ⟨f,hK,hf,_,hk,hkp,_,_,_,_,_,_⟩ :=
    V0808StarCompactGainInputs.phase C.frame h hξ hist step hv
  have hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    V0808GainNativeHaarOrigin.Iso.actual C.p1 ζ hs hv
  have hRaw : RatioTwo (raw k b) := by
    rw [show k = (fun x => f x / VisitComplementDensity.stdDensity x) from hK]
    exact V0808StarCompactGainInputs.raw_ratio f hf b hb
  have hβ : precisionGain v≠0 :=
    (Real.sqrt_pos.mpr (div_pos (by linarith : 0<v) (by linarith : 0<1+v))).ne'
  let e := ContinuousLinearMap.id ℝ (A C)
  obtain ⟨_,hZ,_,_,_,_,_⟩ := V0808GainPairedSignedMoment.jets (prior C) hr D E hE hP hI k hk hkp
    b 0 hb hRaw v hβ e e
  let f₀ := obs E (raw k b)
  let r₀ := ref (prior C) r D
  let m := vol d (M C.p h)
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  obtain ⟨_,hF,hFp⟩ := VisitFullArrayChart.positive_C2_density_of_chart m E hE.smooth hI _ hRaw.smooth hRaw.pos
  have hRef := reference_ratio (prior C) hr D
  have hObs := priced_observed_score E hE hP hI (raw k b)
    (hRaw.smooth.differentiable (by norm_num)) hRaw.pos (ratio_jet hRaw)
  have hL : Jet (fderiv ℝ L) := relative_jet f₀ r₀ (hF.differentiable (by norm_num))
    (hRef.smooth.differentiable (by norm_num)) hFp hRef.pos hObs (ratio_jet hRef)
  let t := ((toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((compL ℝ X (S C) ℝ).flip (inl ℝ X (A C)))
  have hDx : Jet (fun y=>dx (fderiv ℝ L y)) := Jet.linear_after t hL
  let Γ := observed Λ ζ s v rfl E
  let : IsProbabilityMeasure (wide Λ ζ s v) := by
    let β := precisionGain v
    let e := VisitCoefficientPhysicalPath.full β
      (VisitCoefficientPhysicalPath.retained C.p (h+1) ζ s)
    let : IsMarkovKernel (VisitTerminalRoughSourceKernel.source Λ.condKernel β e) := by
      refine ⟨fun x => ?_⟩
      rw [VisitTerminalRoughSourceKernel.apply_source]
      exact VisitImpulseLocalRawMoments.probability (Λ.condKernel x) β e
    change IsProbabilityMeasure (Λ.fst.compProd (VisitTerminalRoughSourceKernel.source Λ.condKernel β e))
    infer_instance
  let : IsProbabilityMeasure Γ := by
    unfold Γ observed
    exact (Measure.isProbabilityMeasure_map_iff
      (hE.smooth.continuous.measurable.comp (measurable_take (grid:=C.p) rfl)).aemeasurable).2 inferInstance
  have hMom := V0808GainStarZeroAnchorInputs.observed_moment Λ
    (phaseLaw_hasMoment C.frame h ξ hist (step+1)).2 C.p1 ζ hs hv E hE.price
  exact ⟨hDx.smooth.continuous,hZ.smooth.continuous,(tame_inner (Tame.jet hDx) (Tame.jet hZ)).int Γ hMom⟩

end
end ColdStartV13.V0808GainChronologicalNativePairL1
#assert_standard_axioms ColdStartV13.V0808GainChronologicalNativePairL1.actual
