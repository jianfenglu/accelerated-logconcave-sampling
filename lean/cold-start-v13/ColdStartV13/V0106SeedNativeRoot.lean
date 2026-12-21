import ColdStartV13.V0106SeedNativeRootCore
import ColdStartV13.V0106SeedLocalPrice

/-! The exact seed bill integrated on the unchanged native array. The
dimension that appears in its determinant is paid by the seed Fisher,
rather than by a spurious dimension-dependent q coefficient. -/
namespace ColdStartV13.V0106SeedNativeRoot
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace ComparisonMomentStep
open VisitArrayConditioning ClockScheduledHstarPrice VisitImpulseNativeRootAvLog
open VisitImpulseNativeStaticRootPack VisitImpulseNativeExactLocal
open ScheduledComparisonLaw ScheduledInitialCoordinates ComparisonTableBounds
open ComparisonTableTree InitialBlockCoordinates VisitRankOneGaussian
open VisitNativeAncestralDensity ExponentialSquareMoment GibbsCurvature
open ModerateInitializationBudget ModerateInitializationEntropy ModerateInitializationMoments
open ApproxLMCTransfer V0106NativeSourceEntropy VisitImpulseScheduledFibrePrice
open KineticCanonicalFisherHistory HeatPosteriorUpper ExactLMCMixing VisitSparePhysical
open VisitGaussianSupply ComparisonTableBounds VisitController VisitGrid
open scoped ENNReal NNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

/-- First-step signed aggregation on exactly the same old/new entropy as
the successor. Its compact Q is zero (Gaussian momentum entrance); the
only extra explicit term is 6000 a times the actual seed Fisher. -/
theorem aggregate : ∃ N : ℕ,∀ {d h : ℕ} (C : Data d), N≤C.A → h+1=C.H → h≤C.k →
    ∀ (θ : ℝ) (step : ℕ) (k : Fin 0→ℝ), C.U 0=0 → (∀x,C.U 0≤C.U x) →
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    let ν := HeatTail.heatLaw (ref C) 1
    let Λ := (stdGaussian (Space d)).prod (stdGaussian (Space d))
    let H := klDiv Λ (ν.prod (stdGaussian (Space d)))
    let A := fun s:ℝ=>ComparisonEntropySchedule.preNoiseEntropy C.frame h θ (ref C) 0 (k,s)
    let G := scaledPotential C.U C.a
    let I := ∫x:Space d,‖positionRelativeScore G x‖^2 ∂stdGaussian (Space d)
    (∫s,(A s).toReal ∂KineticLengthHistoryLaw.lengthScalarLaw)-H.toReal ≤
      (VisitImpulseClockEstimates.clockPrice C*ENNReal.ofReal C.a*
        VisitEdropInitialPaidSignedQ.budget C step Λ ν 0).toReal+6000*C.a*I := by
  obtain ⟨N,hN⟩ := V0106SeedLocalPrice.general
  refine ⟨N,?_⟩
  intro d h C hA hH hh θ step k h0 hMode ν Λ H A G I
  let : IsProbabilityMeasure (ref C) := prior_probability C
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let J₀ := lift (d:=d) (basis (VisitTerminalAllLabels.slot (p:=C.p) (h:=h) none))
  let Y₀ := ArraySpace (VisitTerminalFullArrayPack.M C.p h) d
  let μ := (stdGaussian (Space d)).prod (stdGaussian Y₀)
  let r := rootDefect C.frame (ref C) J₀
  let l := fun z:Space d×Y₀=>∑ w:VisitTerminalAllNodeTape.N C.p h,
    VisitImpulseNativeCompactDefectRead.rawDefect C.frame 0 0 1 w z
  have hr := actual C h0 hMode J₀ (lift_isometry _ (basis_unit _))
  have hl : Integrable l μ := integrable_finsetSum _ (fun w _=>
    (V0106SeedLocalPrice.raw_read C hH 0 0 w).1)
  have hKL := V0106SeedEntropy.normalized_seed_finite C h0 hMode
  have hp := hN C hA Λ (prod_hasMoment std_hasMoment std_hasMoment) ν hKL step
  have hev := V0106SeedLocalPrice.seed_local C hH 0 0 step
  have hbill : (∫z,l z+r z ∂μ)≤
      (VisitImpulseClockEstimates.clockPrice C*ENNReal.ofReal C.a*
        VisitEdropInitialPaidSignedQ.budget C step Λ ν 0).toReal+6000*C.a*I := by
    rw [integral_add hl hr.1]
    exact add_le_add (hev.le.trans hp) hr.2
  have hpos := V0106SeedEntropy.seed_fixed_entropy C hh θ k 0 0 hKL
  have hh0 : 0≤H.toReal+∫z,l z+r z ∂μ := by
    have H0 : 0≤(A (VisitOuterArithmetic.sampleLength (1/16) 0 0)).toReal := ENNReal.toReal_nonneg
    have hpp := hpos.2
    change (A (VisitOuterArithmetic.sampleLength (1/16) 0 0)).toReal-H.toReal≤∫z,l z+r z ∂μ at hpp
    linarith only [H0,hpp]
  have hZ := V0106SeedEntropy.seed_preNoise_integral_le C hh θ h0 hMode k
  have hAfinite := V0106SeedEntropy.seed_preNoise_finite C hh θ h0 hMode k
  have hAM : Measurable A := (ComparisonEntropySchedule.preNoiseEntropy_measurable C.frame h θ (ref C) 0).comp
    (measurable_const.prodMk measurable_id)
  have hz := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ
  change (∫⁻s,A s ∂KineticLengthHistoryLaw.lengthScalarLaw).toReal≤
    (ENNReal.ofReal (H.toReal+∫z,l z+r z ∂μ)).toReal at hz
  rw [ENNReal.toReal_ofReal hh0,←integral_toReal hAM.aemeasurable (ae_lt_top hAM hAfinite)] at hz
  linarith only [hz,hbill]

end
end ColdStartV13.V0106SeedNativeRoot
#assert_standard_axioms ColdStartV13.V0106SeedNativeRoot.actual

#assert_standard_axioms ColdStartV13.V0106SeedNativeRoot.aggregate

#print axioms ColdStartV13.V0106SeedNativeRoot.aggregate
