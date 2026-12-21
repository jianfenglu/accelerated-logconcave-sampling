import ColdStartV13.V0808GainChronologicalUniformRate
import ColdStartV13.V0808GainChronologicalLengthRate
import ColdStartV13.V0808StarCompactGainRateBorel
import ColdStartV13.V0808GainChronologicalPrimitiveSplice
import ColdStartV13.StandardAxiomAudit

/-! Borel readback of the full chronological rate after its exact signed
state integral. The auxiliary fixed mean extends the original mean
jointly; differentiation is only in the physical length or uniform angle,
not in precision. -/
namespace ColdStartV13.V0808GainChronologicalMeanRateBorel
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot not_spare)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.VisitSparePhysical (precisionGain basis)
open ColdStartV13.V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open ColdStartV13.V0808GainNativeTangents (compactPath normalization db)
open ColdStartV13.VisitCoefficientPhysicalPath (retained)
open ColdStartV13.V0808StarCompactGainInputs (allowed allowed_eq)
open ColdStartV13.VisitAmbientGainPDE (raw full)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitChartDivergence (push div)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitRawLogPrice (ratio_jet)
open ColdStartV13.VisitTestedScorePrice (reference_ratio)
open ColdStartV13.VisitDensityRatioCalculus (RatioTwo std_ratio_two)
open ColdStartV13.VisitJetPolyPrice (Jet)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitStackThirdCalculus (PricedThird)
open ColdStartV13.VisitJointPairAdjoint (purePart bil integrated)
open ColdStartV13.VisitFiniteSparePair (sum_expect Xdir Sdir U)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity)
open ColdStartV13.VisitRawScoreGainVelocity (raw_vel_jet)
open ColdStartV13.VisitPricedGainFlux (priced_zero_div)
open ColdStartV13.VisitPricedObservedScore (priced_observed_score)
open ColdStartV13.VisitGainDivergenceCancellation (full_zero)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.V0808GainStarPreshearPayoff (starCoeff pos)
open ColdStartV13.V0808GainEndpointStarMaterial (StarMaterial)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ExponentialSquareMoment (HasMoment map_lipschitz)
open ColdStartV13.GibbsCurvature
open scoped Topology RealInnerProductSpace BigOperators
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "S" => State d (M p h)
local notation "N" => (physicalCount p h+size p h)
local notation "j" => Fin.last N



open V0808StarCompactGainRateBorel (mean mean_meas mean_eq domain)
open V0808StarCompactGainDerivative (expected)
open V0808GainChronologicalReceiver (angleLaw)
open scoped ENNReal
set_option maxHeartbeats 1100000

local notation "T" => ℝ×(ℝ×ℝ)
local notation "V" => ℝ×ℝ

def lengthDomain : Set V := {z|z.1∈Ioo (0:ℝ) (1/16) ∧ 10≤z.2}

private theorem mLength : MeasurableSet lengthDomain :=
  (measurable_fst measurableSet_Ioo).inter (measurable_snd measurableSet_Ici)

private theorem mDomain : MeasurableSet domain :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd.fst measurableSet_Icc).inter (measurable_snd.snd measurableSet_Ici))

private theorem end_one (ζ : Reduction p (h+1)) (s : ℝ) :
    scaledReduction ζ (allowed 1)=ζ ∧ uniformRetained ζ s 1=retained p (h+1) ζ s := by
  have h1 : (allowed 1 : ℝ)=1 := allowed_eq ⟨zero_le_one,le_rfl⟩
  have hr : scaledReduction ζ (allowed 1)=ζ := by
    funext i
    exact Subtype.ext (by change (allowed 1 : ℝ)*(ζ i : ℝ)=_; rw [h1,one_mul])
  refine ⟨hr,?_⟩
  simpa only [h1,hr] using V0808UniformGainColumn.literal ζ s (allowed 1)

private theorem match_length (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction p (h+1))
    (s v : ℝ) (E : S≃S) (k : Joint X→ℝ) (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) :
    expected Λ ζ s v E k P r D 1=V0808GainChronologicalLengthRate.expected Λ ζ v E k P r D s := by
  obtain ⟨hζ,ha⟩ := end_one ζ s
  have hCol : compactPath (h:=h) v (uniformRetained ζ s) 1=
      compactPath (h:=h) v (retained p (h+1) ζ) s := by
    funext i
    unfold compactPath
    rw [ha]
  unfold expected V0808GainChronologicalLengthRate.expected
  dsimp only
  rw [hζ,hCol]

theorem actual (C : Data d) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1))
    {r : ℝ}
    (hr : 0<r) (E : State d (M C.p h)≃State d (M C.p h))
    (hE : PricedThird E) (hEI : Priced E.symm) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1)
    (hS : ∀y,peek (Fin.last (physicalCount C.p h+size C.p h)) (E y)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (physicalCount C.p h+size C.p h)) z)=
      E y+atom (Fin.last (physicalCount C.p h+size C.p h)) z)
    (D : ArraySpace (M C.p h) d→L[ℝ]X)
    (hD : ∀z,D (atom (Fin.last (physicalCount C.p h+size C.p h)) z).2=0) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let μ := V0808PaidGainHessian.prior C
    (Measurable (domain.indicator (fun z : T=>∫y,
      V0808GainChronologicalUniformRate.fullRate ζ z.2.1 z.2.2 z.1 E (k z.2.2) μ r D y
        ∂observed Λ (scaledReduction ζ (allowed z.1)) z.2.1 z.2.2 rfl E))) ∧
    (Measurable (lengthDomain.indicator (fun z : V=>∫y,
      V0808GainChronologicalLengthRate.fullRate ζ z.2 z.1 E (k z.2) μ r D y
        ∂observed Λ ζ z.1 z.2 rfl E))) := by
  intro Λ ℓ P k μ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure μ := V0808PaidGainHessian.prior_probability C
  have hK := V0808CanonicalOldLikelihood.actual C.frame h hξ history step
  have mk : Measurable k.uncurry := hK.1
  have mJ : Measurable (mean ζ E k μ r D) := mean_meas ζ E hE.smooth hI k mk
    (fun p hp=>⟨(hK.2 p hp).1,(hK.2 p hp).2.1⟩) μ hr D
  refine ⟨?_,?_⟩
  · apply V0808MeasuredClockDerivative.actual _ _ mJ domain mDomain
    rintro ⟨θ,s,v⟩ ⟨ht,hs,hv⟩
    have hd := (V0808GainChronologicalUniformRate.actual C hξ history step ζ hs hv ht hr E hE hEI hI hX hS hShift D hD).1
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact mean_eq Λ C.p1 ζ hs hv ⟨hu.1.le,hu.2.le⟩ E hE.smooth hI hS hShift k
      (hK.2 v hv).1 (hK.2 v hv).2.1 (hK.2 v hv).2.2 μ hr D hD
  · have mJ' : Measurable (fun z : V=>mean ζ E k μ r D (1,z)) :=
      mJ.comp (measurable_const.prodMk measurable_id)
    apply V0808MeasuredClockDerivative.actual _ _ mJ' lengthDomain mLength
    rintro ⟨s,v⟩ ⟨hs,hv⟩
    have hd := (V0808GainChronologicalLengthRate.actual C hξ history step ζ hv hs hr E hE hEI hI hX hS hShift D hD).1
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact (mean_eq Λ C.p1 ζ ⟨hu.1.le,hu.2.le⟩ hv ⟨zero_le_one,le_rfl⟩ E hE.smooth hI hS hShift k
      (hK.2 v hv).1 (hK.2 v hv).2.1 (hK.2 v hv).2.2 μ hr D hD).trans
      (match_length Λ ζ u v E (k v) μ r D)

/-- Promote the uniform numeric slice payment to the genuine θ product
L¹ required by the FTC splice, with the same coefficient. -/
theorem paidAngle {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (R : ℝ×Y→ℝ) (mR : Measurable R) (P : ℝ)
    (paid : ∀ᵐ θ ∂angleLaw,Integrable (fun y=>R (θ,y)) ν ∧ (∫y,|R (θ,y)| ∂ν)≤P) :
    Integrable R (angleLaw.prod ν) ∧ (∫q,|R q| ∂angleLaw.prod ν)≤P := by
  have mN : Measurable (fun θ=>∫y,‖R (θ,y)‖ ∂ν) :=
    (mR.norm.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable
  have hN : ∀ᵐ θ ∂angleLaw,(∫y,‖R (θ,y)‖ ∂ν)≤P :=
    paid.mono (fun θ h=>by simpa only [Real.norm_eq_abs] using h.2)
  have iN : Integrable (fun θ=>∫y,‖R (θ,y)‖ ∂ν) angleLaw := by
    apply (integrable_const P).mono' mN.aestronglyMeasurable
    filter_upwards [hN] with θ hθ
    simpa only [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))] using hθ
  have hI := (integrable_prod_iff mR.aestronglyMeasurable).mpr ⟨paid.mono (fun θ h=>h.1),iN⟩
  refine ⟨hI,?_⟩
  rw [integral_prod _ hI.abs]
  have hh := integral_mono_ae iN (integrable_const P) hN
  rw [integral_const,probReal_univ,one_smul] at hh
  simpa only [Real.norm_eq_abs] using hh

end
end ColdStartV13.V0808GainChronologicalMeanRateBorel
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMeanRateBorel.actual
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMeanRateBorel.paidAngle
