import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarWindowData
import ColdStartV13.V0808GainStarAngularOuter
import ColdStartV13.V0808GainIntegratedSignedOuter

/-! From the two native square banks to the signed original endpoint price. -/
namespace ColdStartV13.V0808GainStarEndpointPrice
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitStackAuxiliaryTreeRestriction (select)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open VisitFiniteGaussianProjection (TameRatio)
open VisitComplementDensity (stdDensity)
open VisitNativeTraceRead (atom peek peek_atom)
open VisitNativeArrayBilinear (B G)
open VisitNativeBracketNormalization (fibreMap)
open VisitActualAngularMixed (Z correction)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitActualMatrixAdjoint (std)
open VisitNativeTranslatedReference (ref)
open VisitNativeAugmentedTest (intoN)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitMomentumRegression (absoluteGain physical_noise_lower)
open VisitCoefficientPhysicalPath (tangent full dot mass)
open VisitPositionMixedScore (momScore)
open VisitGeneralSideFrame (Frame Regular)
open VisitGeneralGainClock (time)
open VisitRetainedOUProjection (retainedLower)
open V0808InitialSideFrame (gain lower_gain)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open V0808GainUniformPhysicalTangent (test)
open V0808GainNativeTangents (compactPath db)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarHeldWitness (ψ₁ ψ₂)
open V0808GainStarCanonicalRows (rowPair)
open V0808StarCompactGainDerivative (expected signedRate)
open V0808PaidGainHessian (prior)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808GainConditionalHaar.SideObservation (observeKernel observeKernel_markov)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable rejoin_side_split)
open V0808GainPhysicalSplitHaar (retainedBase spareDensity)
open V0808GainPhysicalSplitMap (split split_cont)
open V0808GainNativeSplitOrigin (unitRaw)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (readBlock frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open V0808CanonicalOldLikelihood (canonical)
open RelativeDeBruijn (densityLaw)
open scoped ContDiff ENNReal BigOperators ProbabilityTheory MeasureTheory Interval
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "j" C:max => Fin.last (physicalCount (Data.p C) h+size (Data.p C) h)
local notation "r" => (1-(1/2:ℝ)^2)

open V0808GainStarSignedRead (value spare)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainUpperSideThinLog (sidePotential)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open ExponentialSquareMoment (HasMoment map_lipschitz)

open VisitGeneralMixedNormalize (price)
open V0808GainStarUpperPositionPrice (charge)
open V0808GainNativeWindowB2Charge (window)
open V0808GainUniformPhysicalTangent (uniform)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open V0808OldPositionFisher (potential)
open HeatTail (heatLaw)
open HeatEndpoint (isProbabilityMeasure_heatLaw)
open VisitTerminalNativeTail (Kex)
open VisitPrecisionAverage (endPoint)
open OuterTableColumns (bracketMeasure)
open V0808GainIntegratedSignedOuter (WindowData Price)
open V0808StarCompactGainInputs (allowed allowed_eq)
open V0808StarCompactGainRateBorel (domain)
open InformationTheory
open VisitMatrixEntropyEndpoints (dimension)
open V0808GainNativePairedWindow (Inputs markEnergy scoreEnergy)



local notation "T" => ℝ×ℝ



set_option maxHeartbeats 1450000 in
/-- Exact two-charge join for either physical length law. The normal
charge assumptions mention only the displayed scalar integrals; they
are independent of the signed integrand and use the original rows. -/
theorem apply_bills (C : Data d) (k : ℕ)
    (μ : Measure ℝ) [SFinite μ] (hμ : μ univ≤1)
    (s : T→ℝ) (mS : Measurable s) (F G : T→ℝ≥0∞) (mF : Measurable F) (mG : Measurable G)
    (M I J PF PG : ℝ) (hM : 0≤M) (hI : 0≤I) (hJ : 0≤J) (hPF : 0≤PF) (hPG : 0≤PG) :
    let T₀ := M+I+Precision.ξ C.A C.k C.κ*J+(Precision.ε₀ C.A C.k)^2
    let B := C.q⁻¹^660*(1+I+J)
    let Cw := (10/9:ℝ)*(4*price k C.L (1/8) (1/2))*√(2:ℝ)
    let ρ := bracketMeasure C.L
    (∫⁻s,∫⁻p,F (s,p) ∂ρ ∂μ)≤ENNReal.ofReal ((C.a*PF)*T₀) →
    (∫⁻s,∫⁻p,G (s,p) ∂ρ ∂μ)≤ENNReal.ofReal (PG*T₀) →
    (∀ᵐ z ∂μ,WindowData C.L Cw s (fun q=>(F q).toReal) (fun q=>(G q).toReal)
      (fun _=>B) (fun _=>B) z) →
    Integrable s (μ.prod ρ) ∧
    (∫q,|s q| ∂μ.prod ρ)≤(Cw*Real.exp 3*√(PF+1)*√(PG+1))*√C.a*T₀ := by
  intro T₀ B Cw ρ hF hG hW
  have hξ : 0≤Precision.ξ C.A C.k C.κ := by unfold Precision.ξ; positivity
  have nT : 0≤T₀ := by unfold T₀; positivity
  have nq : 0≤C.q⁻¹ := (by norm_num : (0:ℝ)≤2).trans (VisitTerminalRoughLagPolynomial.qInv_ge_two C)
  have nB : 0≤B := by unfold B; positivity
  have nCw : 0≤Cw := by
    unfold Cw price VisitGeneralMixedNormalize.priceCore VisitGeneralSelectedBudget.cap
    positivity
  have hXF : (∫⁻s,∫⁻p,ENNReal.ofReal (F (s,p)).toReal ∂ρ ∂μ)≤
      ENNReal.ofReal ((C.a*PF)*T₀) :=
    (lintegral_mono (fun s=>lintegral_mono (fun p=>ENNReal.ofReal_toReal_le))).trans hF
  have hXG : (∫⁻s,∫⁻p,ENNReal.ofReal (G (s,p)).toReal ∂ρ ∂μ)≤
      ENNReal.ofReal (PG*T₀) :=
    (lintegral_mono (fun s=>lintegral_mono (fun p=>ENNReal.ofReal_toReal_le))).trans hG
  have hB : (∫⁻ _ : ℝ,ENNReal.ofReal B ∂μ)≤ENNReal.ofReal B := by
    rw [lintegral_const]
    exact (mul_le_mul' le_rfl hμ).trans_eq (mul_one _)
  obtain ⟨hi,_,_,hp⟩ := V0808GainIntegratedSignedOuter.actual μ C.L C.pars.2.2 nCw
    s (fun q=>(F q).toReal) (fun q=>(G q).toReal) mS (ENNReal.measurable_toReal.comp mF)
    (ENNReal.measurable_toReal.comp mG) (fun _=>ENNReal.toReal_nonneg)
    (fun _=>ENNReal.toReal_nonneg) (fun _=>B) (fun _=>B) measurable_const measurable_const
    (fun _=>nB) (fun _=>nB) (mul_nonneg (mul_nonneg C.pars.1.le hPF) nT) (mul_nonneg hPG nT) nB nB hXF hXG hB hB hW
  exact ⟨hi,hp.trans (V0808GainStarChargeScalars.compensated C Cw I J M PF PG
    ((C.a*PF)*T₀) (PG*T₀) B B nCw hI hJ hM hPF hPG le_rfl le_rfl le_rfl le_rfl)⟩

end
end ColdStartV13.V0808GainStarEndpointPrice
#assert_standard_axioms ColdStartV13.V0808GainStarEndpointPrice.apply_bills
