import ColdStartV13.V0903SeedFirstStepLink
import ColdStartV13.V0903OriginalOutputIntegral
import ColdStartV13.V0903SeedOriginalBudget
import ColdStartV13.V0903SeedTargetEntrance
import ColdStartV13.V0903OriginalSeedMaximum
import ColdStartV13.V0903SeedGaussianClosed
import ColdStartV13.V0106SeedEntropy
import ColdStartV13.VisitImpulseClockQEnvelopeCoefficients

/-! Initial signed projection with the manuscript's true Gaussian seed and
true first-successor bill. The verified real Gaussian seed bound pays
the local invoice with coefficient one; the published q-envelope remains
unchanged. No arbitrary reference for the successor. -/
namespace ColdStartV13.V0903SeedOriginalFirstStep
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitImpulseNativeRootAvLog (ref)
open GibbsCurvature KineticLengthHistoryLaw RandomLengthDisintegration
open KineticActualHistoryAveraging KineticCanonicalFisherHistory
open V0106NativeSourceEntropy (prior_probability)
open ModerateInitializationEntropy ModerateInitializationMoments ComparisonEntropySchedule
open PhysicalLengthReplay (seedLaw)
open VisitImpulseClockQEnvelope (qEnvelope one_le q_finite)
open scoped ENNReal NNReal
noncomputable section

theorem actual : ∃minA:ℕ,∀{d:ℕ}[Nontrivial (Space d)](D:Data d),minA≤D.A →
    D.U 0=0 → (∀x,D.U 0≤D.U x) →
    ∀(hist:ℕ→ℝ×ℝ),
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let ε:=Precision.ε₀ D.A D.k
    letI : IsProbabilityMeasure (ref D):=prior_probability D
    let V:=J (scaledPotential D.U D.a)
    let k:=pastLengths 0 hist
    let k':=fun s=>appendScalar 0 (k,s)
    let A:=fun s=>preNoiseEntropy D.frame h ξ (ref D) 0 (k,s)
    let H:=fun s=>(sourcePhaseEntropy D.frame h ξ 1 (gibbs V) (k' s)).toReal
    let R:=sourceRegularizer D.frame h ξ V (1/32) 0 k
    let G:=(∫s,(A s).toReal ∂lengthScalarLaw)-(∫s,H s ∂lengthScalarLaw)
    let N:=fun s=>V0903QuantitativeRefresh.after D h ξ 1 (k' s)
    Integrable N lengthScalarLaw ∧
      -((65536-33/2)*G+(33/2)*(12*D.L+6000)*131072*R+
        (33/2)*(qEnvelope D.q⁻¹).toReal*sqrt D.a*ε^2)≤∫s,N s ∂lengthScalarLaw :=by
  obtain ⟨minA,bill⟩:=V0903SeedGaussianClosed.actual
  refine ⟨minA,?_⟩
  intro d _ D hA h0 hm hist h ξ ε V k k' A H R G N
  let : IsProbabilityMeasure (ref D):=prior_probability D
  have eqH:h+1=D.H:=by dsimp [h,Data.H];have :=D.k16;omega
  have hh:h≤D.k:=by dsimp [h,Data.H];omega
  let ν := HeatTail.heatLaw (ref D) 1
  let Λ := seedLaw d
  let W := scaledPotential D.U D.a
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have af : (∫⁻s,A s ∂lengthScalarLaw)≠⊤ :=
    V0106SeedEntropy.seed_preNoise_finite D hh ξ h0 hm k
  have strong :
      (∫s,(A s).toReal ∂lengthScalarLaw)-(klDiv Λ (ν.prod (stdGaussian (Space d)))).toReal
      ≤ D.a*ε^2+6000*D.a*(∫x,‖positionRelativeScore W x‖^2 ∂stdGaussian (Space d)) :=
    bill D hA eqH hh ξ k h0 hm
  have bi :
      (∫s,(A s).toReal ∂lengthScalarLaw)-(klDiv Λ (ν.prod (stdGaussian (Space d)))).toReal
      ≤ (1*ENNReal.ofReal D.a*(D.maximum 0 Λ+(0:ℝ≥0∞)+ENNReal.ofReal ξ*Data.excess Λ ν+
          ENNReal.ofReal ε^2)).toReal+
        6000*D.a*(∫x,‖positionRelativeScore W x‖^2 ∂stdGaussian (Space d)) := by
    change _ ≤ (1*ENNReal.ofReal D.a*(D.maximum 0 (seedLaw d)+(0:ℝ≥0∞)+
      ENNReal.ofReal (Precision.ξ D.A D.k D.κ)*Data.excess (seedLaw d) ν+
      ENNReal.ofReal (Precision.ε₀ D.A D.k)^2)).toReal+_
    rw [V0903SeedOriginalBudget.real_charge D 0 ν 1,ENNReal.toReal_one,one_mul]
    exact strong
  exact V0903SeedFirstStepLink.actual D h0 hm hist 1 (qEnvelope D.q⁻¹)
    (one_le _) (q_finite _) af bi

end
end ColdStartV13.V0903SeedOriginalFirstStep
#assert_standard_axioms ColdStartV13.V0903SeedOriginalFirstStep.actual
#print axioms ColdStartV13.V0903SeedOriginalFirstStep.actual
