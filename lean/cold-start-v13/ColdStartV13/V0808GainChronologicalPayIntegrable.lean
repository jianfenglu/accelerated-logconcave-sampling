import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMixedWindowRead
import ColdStartV13.V0808GainChronologicalSideFrames
import ColdStartV13.V0808GainStarZeroAnchorInputs
import ColdStartV13.V0808GainStarHeightCast
import ColdStartV13.V0808StarCompactGainInputs

/-! Both signed mixed payoffs are Bochner-integrable at every admitted
point on the actual chronological observed law, before the signed
average is transferred across the canonical side. -/
namespace ColdStartV13.V0808GainChronologicalPayIntegrable
open Set MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitJointPhaseWhite (Joint)
open V0808GainChronologicalSideFrames (radial)
open V0808GainChronologicalMixedMarks (direction)
open V0808GainChronologicalMixedWindowRead (payOne payTwo)
open V0808GainB2SelectedAv (oldLikelihood)
open V0808PaidGainHessian (prior)
open VisitStackThirdCalculus (PricedThird)
open VisitStackPriceCalculus (Priced)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open VisitDensityRatioCalculus (RatioTwo)
open VisitAmbientGainPDE (raw)
open ExponentialSquareMoment (HasMoment)
open scoped ContDiff ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h

theorem actual (C : Data d) (H : C.H=h+1) (history : ℕ→ℝ×ℝ) (step : ℕ)
    {ξ : ℝ} (hξ : 0<ξ) (ζ : Reduction C.p C.H) (u : Fin (Total C.p (h+1))→ℝ)
    {s p r : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hr : 0<r)
    (D : A C→L[ℝ]X) (E : S C≃S C)
    (hE : PricedThird E) (hIP : Priced E.symm) (hI : ContDiff ℝ 3 E.symm) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let k := oldLikelihood C h ξ history step
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let b := column ζ₀ s p
    let w := direction ζ₀ u s p
    let Γ := observed Λ ζ s p H E
    Integrable (payOne (prior C) r D E (Fin.last (N C)) (k p) b w p) Γ ∧
      Integrable (payTwo (prior C) r D E (radial C).toContinuousLinearMap
        (radial C).symm.toContinuousLinearMap (Fin.last (N C)) (k p) b w p) Γ := by
  intro Λ k ζ₀ b w Γ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  obtain ⟨f,hEq,hF,hLaw,hk,hkP,_⟩ := V0808StarCompactGainInputs.phase C.frame h hξ history step hp
  have hQ : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    VisitStackAuxiliaryFixedLengthIsometry.actual (d:=d) C.p1 ζ₀ hs hp
  have hR : RatioTwo (raw (k p) b) := by
    rw [show k p=(fun y=>f y/VisitComplementDensity.stdDensity y) from hEq]
    exact V0808StarCompactGainInputs.raw_ratio f hF b hQ
  have hζ : (H.symm ▸ ζ₀ : Reduction C.p C.H)=ζ :=
    V0808GainStarHeightCast.round H.symm ζ
  have hΓ : HasMoment Γ := by
    unfold Γ
    rw [←hζ,V0808GainStarHeightCast.observed_eq H]
    exact V0808GainStarZeroAnchorInputs.observed_moment Λ
      (phaseLaw_hasMoment C.frame h ξ history (step+1)).2 C.p1 ζ₀ hs hp E hE.price
  let : IsFiniteMeasure Γ := VisitNativeObservedMoment.finite_of_moment hΓ
  exact V0808GainChronologicalMixedWindowRead.integrable (prior C) hr D E hE hIP hI
    (radial C).toContinuousLinearMap (radial C).symm.toContinuousLinearMap (Fin.last (N C))
    (k p) hk hkP b w hQ hR hp Γ hΓ

end
end ColdStartV13.V0808GainChronologicalPayIntegrable
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPayIntegrable.actual
