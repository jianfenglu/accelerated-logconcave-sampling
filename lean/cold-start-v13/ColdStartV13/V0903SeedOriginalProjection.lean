import ColdStartV13.V0903SeedProjectionCore
import ColdStartV13.V0903SeedOriginalFirstStep
import ColdStartV13.V0903SeedOriginalFullMean
import ColdStartV13.V0903SeedAssembleTariff
import ColdStartV13.V0106SeedEntropy
import ColdStartV13.VisitImpulseClockQEnvelopeCoefficients
import ColdStartV13.V0903QuantitativeTerminalMeans

namespace ColdStartV13.V0903SeedOriginalProjection
open Set Real MeasureTheory ProbabilityTheory
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitTerminalAllNodeTape (B)
open VisitTerminalFullArrayPack (native)
open VisitSubarrayCoordinates (spareCompletion)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open V0903TimeOriginalFamily (fill)
open VisitStackAuxiliaryFullLabels (M)
open VisitNativeAncestralDensity (vol)
open VisitJointPhaseWhite (Joint)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open RelativeDeBruijn (densityLaw)
open KineticLengthHistoryLaw RandomLengthDisintegration
open KineticActualHistoryAveraging KineticCanonicalFisherHistory ComparisonEntropySchedule
open GibbsCurvature (gibbs scaledPotential)
open V0903QuantitativeTerminalMeans (full)
open V0903QuantitativeRefresh (after)
open V0106NativeSourceEntropy (prior_probability)
open VisitImpulseNativeRootAvLog (ref)
open VisitImpulseClockQEnvelope (qEnvelope)
open PhysicalLengthReplay (seedLaw)
open scoped ENNReal
noncomputable section

/-- Initial, as opposed to positive history. Holds on the SAME native chart
(and in fact on every original reduced native chart with the stated jets).
The old seed likelihood is identically 1, but the true first successor is
not the seed and retains its unchanged heat/Gibbs reference. -/
theorem actual : ∃minA:ℕ,∀{d:ℕ}[Nontrivial (Space d)](D:Data d), minA≤D.A →
    D.U 0=0 → (∀x,D.U 0≤D.U x) →
    let h:=D.H-1
    ∀ (hist:ℕ→ℝ×ℝ) (E:B D.p h d≃B D.p h d) (_:ContDiff ℝ 3 E) (_:ContDiff ℝ 3 E.symm)
      (ζ:Reduction D.p (h+1))(J:Space d→ℝ),
    let ξ:=Precision.ξ D.A D.k D.κ
    let ε:=Precision.ε₀ D.A D.k
    let V:=ModerateInitializationEntropy.J (scaledPotential D.U D.a)
    letI : IsProbabilityMeasure (ref D):=prior_probability D
    let η:=physicalCoeffs ζ
    let Λ:=seedLaw d
    let μ:=fun s=>(fill Λ (spareCompletion (η s))).map (native E)
    let old:Joint (Space d)→ℝ:=fun _=>1
    let f:=fun s=>obs (native E) (raw old (spareCompletion (η s)))
    let Cf:=fun s=>full D.L (μ s) (f s) J (η s)
    let k:=pastLengths 0 hist
    let k':=fun s=>appendScalar 0 (k,s)
    let N:=fun s:ℝ=>after D h ξ 1 (k' s)
    let Cnow:=after D h ξ 0 k
    let M':=(D.maximum 0 Λ).toReal
    let I₀:=canonicalFisher D.frame h ξ V 0 k
    let R:=sourceRegularizer D.frame h ξ V (1/32) 0 k
    let G:=(∫s,(preNoiseEntropy D.frame h ξ (ref D) 0 (k,s)).toReal ∂lengthScalarLaw)-
      (∫s,(sourcePhaseEntropy D.frame h ξ 1 (gibbs V) (k' s)).toReal ∂lengthScalarLaw)
    (∀s∈Icc (0:ℝ) (1/16),μ s=densityLaw (vol d (M D.p h)) (f s) ∧ Cf s=0) ∧
      M'=0 ∧ Cnow=0 ∧ Integrable Cf lengthScalarLaw ∧ Integrable N lengthScalarLaw ∧
      ((∫s,Cf s ∂lengthScalarLaw)-Cnow)-M'/8-
        V0903SeedAssembleTariff.coef D.L*(R+G+ε^2)-
          V0903SeedAssembleTariff.clock ((qEnvelope D.q⁻¹).toReal)*sqrt D.a*(I₀+ε^2)≤
        (∫s,N s ∂lengthScalarLaw)-Cnow:=by
  obtain ⟨minA,step⟩:=V0903SeedOriginalFirstStep.actual
  refine ⟨minA,?_⟩
  intro d _ D hA h0 hm h hist E de di ζ J ξ ε V η Λ μ old f Cf k k' N Cnow M' I₀ R G
  let : IsProbabilityMeasure (ref D):=prior_probability D
  have hh:h≤D.k:=by dsimp [h,Data.H];omega
  exact V0903SeedProjectionCore.actual D h0 hm hist E de di ζ J (qEnvelope D.q⁻¹)
    (V0106SeedEntropy.seed_preNoise_finite D hh ξ h0 hm k)
    (step D hA h0 hm hist)
end
end ColdStartV13.V0903SeedOriginalProjection
#assert_standard_axioms ColdStartV13.V0903SeedOriginalProjection.actual
#print axioms ColdStartV13.V0903SeedOriginalProjection.actual
