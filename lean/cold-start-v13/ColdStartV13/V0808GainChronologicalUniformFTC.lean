import ColdStartV13.V0808GainChronologicalUniformRate
import ColdStartV13.V0808StarCompactGainFTC
import ColdStartV13.V0808GainChronologicalReceiver
import ColdStartV13.StandardAxiomAudit

/-! The chronological fixed-precision uniform-gain primitive: the endpoint
law is the exact observed original star-coordinate law from the chosen
chronological chart, but the rate includes the actual translated-centre
Hessian contribution. -/
namespace ColdStartV13.V0808GainChronologicalUniformFTC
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
open ColdStartV13.VisitCoefficientPhysicalPath (tangent)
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


open V0808StarCompactGainDerivative (expected)
open V0808GainChronologicalUniformRate (fullRate)
open V0808GainChronologicalReceiver (angleLaw)
set_option maxHeartbeats 900000

theorem actual (C : Data d) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1))
    {s v r : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v)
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
    let k := canonical P ℓ ξ v
    let μ := V0808PaidGainHessian.prior C
    let J := expected Λ ζ s v E k μ r D
    let rate := fun θ=>∫ y,fullRate ζ s v θ E k μ r D y
      ∂observed Λ (scaledReduction ζ (allowed θ)) s v rfl E
    ContinuousOn J (Icc (0:ℝ) 1) ∧ Integrable rate angleLaw ∧
      J 1-J 0=∫θ,rate θ ∂angleLaw := by
  intro Λ ℓ P k μ J rate
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure μ := V0808PaidGainHessian.prior_probability C
  obtain ⟨f,hEq,hf,hLaw,hk,hkp,hkJ,B,b₀,hB,hb₀,hTop⟩ :=
    V0808StarCompactGainInputs.phase C.frame h hξ history step hv
  have hCont : ContinuousOn J (Icc (0:ℝ) 1) :=
    V0808StarCompactGainClosed.closed Λ (phaseLaw_hasMoment C.frame h ξ history (step+1)).2
      C.p1 ζ hs hv k f hEq hf hk hkp hkJ hLaw hB hb₀ hTop E hE hEI hI hS hShift μ hr D hD
  have hInt : IntervalIntegrable (deriv J) volume 0 1 :=
    V0808StarCompactGainFTC.integrable Λ (phaseLaw_hasMoment C.frame h ξ history (step+1)).2
      C.p1 ζ hs hv k f hEq hf hk hkp hkJ hLaw hB hb₀ hTop E hE hEI hI hS hShift μ hr D hD
  have hd (θ : ℝ) (hθ : θ∈Ioo (0:ℝ) 1) : HasDerivAt J (rate θ) θ :=
    (V0808GainChronologicalUniformRate.actual C hξ history step ζ hs hv hθ hr E hE hEI hI hX hS hShift D hD).1
  have hRate : IntervalIntegrable rate volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0:ℝ)≤1)] at hInt ⊢
    exact (integrableOn_congr_fun (fun t ht=>(hd t ht).deriv) measurableSet_Ioo).mp hInt
  refine ⟨hCont,?_,?_⟩
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hRate
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hCont hd hRate
    rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc] at h
    exact h.symm

end
end ColdStartV13.V0808GainChronologicalUniformFTC
#assert_standard_axioms ColdStartV13.V0808GainChronologicalUniformFTC.actual
#print axioms ColdStartV13.V0808GainChronologicalUniformFTC.actual
