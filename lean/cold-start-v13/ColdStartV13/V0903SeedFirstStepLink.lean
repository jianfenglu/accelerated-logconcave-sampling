import ColdStartV13.V0903OriginalOutputIntegral
import ColdStartV13.V0903SeedOriginalBudget
import ColdStartV13.V0903SeedTargetEntrance

namespace ColdStartV13.V0903SeedFirstStepLink
open MeasureTheory ProbabilityTheory InformationTheory Real
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitImpulseNativeRootAvLog (ref)
open GibbsCurvature KineticLengthHistoryLaw RandomLengthDisintegration
open KineticActualHistoryAveraging KineticCanonicalFisherHistory
open V0106NativeSourceEntropy (prior_probability)
open ModerateInitializationEntropy ModerateInitializationMoments ComparisonEntropySchedule
open PhysicalLengthReplay (seedLaw)
open scoped ENNReal NNReal
noncomputable section
/-- Exact native receiver for the separately produced first-visit entropy bill.
The two premises after definitions are *precisely* the original
V0106SeedEntropy.seed_preNoise_finite and V0106SeedNativeRoot.aggregate outputs.
This receiving lemma is not a proof of those upstream results. -/
theorem actual {d:ℕ}[Nontrivial (Space d)](D:Data d)(h0:D.U 0=0)(hm:∀x,D.U 0≤D.U x)
    (hist:ℕ→ℝ×ℝ)(P Q:ℝ≥0∞)(hQ:P≤Q)(fq:Q≠⊤):
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let ε:=Precision.ε₀ D.A D.k
    letI : IsProbabilityMeasure (ref D):=prior_probability D
    let W:=scaledPotential D.U D.a
    let V:=J W
    let k:=pastLengths 0 hist
    let k':=fun s=>appendScalar 0 (k,s)
    let ν:=HeatTail.heatLaw (ref D) 1
    let Λ:=seedLaw d
    let H₀:=klDiv Λ (ν.prod (stdGaussian (Space d)))
    let A:=fun s=>preNoiseEntropy D.frame h ξ (ref D) 0 (k,s)
    let H:=fun s=>(sourcePhaseEntropy D.frame h ξ 1 (gibbs V) (k' s)).toReal
    let R:=sourceRegularizer D.frame h ξ V (1/32) 0 k
    let G:=(∫s,(A s).toReal ∂lengthScalarLaw)-(∫s,H s ∂lengthScalarLaw)
    let N:=fun s=>V0903QuantitativeRefresh.after D h ξ 1 (k' s)
    (∫⁻s,A s ∂lengthScalarLaw)≠⊤ →
    (∫s,(A s).toReal ∂lengthScalarLaw)-H₀.toReal≤
       (P*ENNReal.ofReal D.a*(D.maximum 0 Λ+(0:ℝ≥0∞)+ENNReal.ofReal ξ*Data.excess Λ ν+
         ENNReal.ofReal ε^2)).toReal +6000*D.a*(∫x,‖positionRelativeScore W x‖^2 ∂stdGaussian (Space d)) →
    Integrable N lengthScalarLaw ∧
      -((65536-33/2)*G+(33/2)*(12*D.L+6000)*131072*R+
      (33/2)*Q.toReal*sqrt D.a*ε^2)≤∫s,N s ∂lengthScalarLaw:=by
  intro h ξ ε W V k k' ν Λ H₀ A H R G N af bi
  let : IsProbabilityMeasure (ref D):=prior_probability D
  let : IsProbabilityMeasure ν:=HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let I:=canonicalFisher D.frame h ξ V 0 k
  obtain ⟨iN,bd⟩:=V0903OriginalOutputIntegral.actual D h hist 0 af
  change -(65536*G+33/2*(∫s,H s ∂lengthScalarLaw))≤∫s,N s ∂lengthScalarLaw at bd
  obtain ⟨_,hi,iread,ir⟩:=V0903SeedTargetEntrance.actual D h0 hm h ξ k
  change H₀.toReal≤12*(D.L:ℝ)*I at hi
  change I=∫x,‖positionRelativeScore W x‖^2 ∂stdGaussian (Space d) at iread
  have ep:(P*ENNReal.ofReal D.a*(D.maximum 0 Λ+(0:ℝ≥0∞)+ENNReal.ofReal ξ*Data.excess Λ ν+
      ENNReal.ofReal ε^2)).toReal=P.toReal*D.a*ε^2:=V0903SeedOriginalBudget.real_charge D 0 ν P
  rw [←iread,ep] at bi
  have bg:G=(∫s,(A s).toReal ∂lengthScalarLaw)-(∫s,H s ∂lengthScalarLaw):=rfl
  have ii:0≤I:=canonicalFisher_nonneg D.frame h ξ V 0 k
  exact ⟨iN,V0903SeedOriginalBudget.wire bi bg hi ir ii bd D.pars.1.le D.pars.2.1
    (ENNReal.toReal_mono fq hQ) ENNReal.toReal_nonneg⟩
end
end ColdStartV13.V0903SeedFirstStepLink
#assert_standard_axioms ColdStartV13.V0903SeedFirstStepLink.actual
#print axioms ColdStartV13.V0903SeedFirstStepLink.actual
