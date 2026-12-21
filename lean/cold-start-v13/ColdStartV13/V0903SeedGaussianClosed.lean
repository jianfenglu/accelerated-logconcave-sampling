import ColdStartV13.V0106SeedNativeRootCore
import ColdStartV13.V0106SeedEntropy
import ColdStartV13.V0903SeedLocalGaussianRow

/-! Original first-step signed bound with the genuine Gaussian local-row
proof and the unchanged checked native root body above. This is the
stronger real estimate before conversion to the legacy clock tariff. -/
namespace ColdStartV13.V0903SeedGaussianClosed
open MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning ClockScheduledHstarPrice
open VisitImpulseNativeRootAvLog VisitImpulseNativeStaticRootPack
open V0106NativeSourceEntropy GibbsCurvature ModerateInitializationEntropy ModerateInitializationMoments VisitSparePhysical
open VisitRankOneGaussian InitialBlockCoordinates
open scoped ENNReal
noncomputable section

theorem local_actual :
    ∃ N : ℕ, ∀ {d h : ℕ} (C : Data d), N≤C.A → h+1=C.H →
    let μ := (stdGaussian (Space d)).prod (stdGaussian (ArraySpace (VisitTerminalFullArrayPack.M C.p h) d))
    Integrable (fun z=>∑ w : VisitTerminalAllNodeTape.N C.p h,
        VisitImpulseNativeCompactDefectRead.rawDefect C.frame 0 0 1 w z) μ ∧
      (∫z,∑ w : VisitTerminalAllNodeTape.N C.p h,
        VisitImpulseNativeCompactDefectRead.rawDefect C.frame 0 0 1 w z ∂μ)
        ≤ C.a * (Precision.ε₀ C.A C.k)^2 := by
  obtain ⟨N,hRows⟩ := V0903SeedLocalGaussianRow.actual
  exact ⟨N, fun C hA hH => V0903SeedGaussianAggregation.actual C hH (hRows C hA hH)⟩

theorem actual :
    ∃ N : ℕ,∀ {d h : ℕ} (C : Data d), N≤C.A → h+1=C.H → h≤C.k →
    ∀ (θ : ℝ) (k : Fin 0→ℝ), C.U 0=0 → (∀x,C.U 0≤C.U x) →
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    let ν := HeatTail.heatLaw (ref C) 1
    let Λ := (stdGaussian (Space d)).prod (stdGaussian (Space d))
    let H := klDiv Λ (ν.prod (stdGaussian (Space d)))
    let A := fun s:ℝ=>ComparisonEntropySchedule.preNoiseEntropy C.frame h θ (ref C) 0 (k,s)
    let G := scaledPotential C.U C.a
    let I := ∫x:Space d,‖positionRelativeScore G x‖^2 ∂stdGaussian (Space d)
    (∫s,(A s).toReal ∂KineticLengthHistoryLaw.lengthScalarLaw)-H.toReal ≤
      C.a*(Precision.ε₀ C.A C.k)^2+6000*C.a*I := by
  obtain ⟨N,hN⟩ := local_actual
  refine ⟨N,?_⟩
  intro d h C hA hH hh θ k h0 hMode ν Λ H A G I
  let : IsProbabilityMeasure (ref C) := prior_probability C
  let J₀ := lift (d:=d) (basis (VisitTerminalAllLabels.slot (p:=C.p) (h:=h) none))
  let Y := ArraySpace (VisitTerminalFullArrayPack.M C.p h) d
  let μ := (stdGaussian (Space d)).prod (stdGaussian Y)
  let r := rootDefect C.frame (ref C) J₀
  let l := fun z:Space d×Y=>∑ w:VisitTerminalAllNodeTape.N C.p h,
    VisitImpulseNativeCompactDefectRead.rawDefect C.frame 0 0 1 w z
  have hr := V0106SeedNativeRoot.actual C h0 hMode J₀ (lift_isometry _ (basis_unit _))
  have hl := hN C hA hH
  have hbill : (∫z,l z+r z ∂μ)≤C.a*(Precision.ε₀ C.A C.k)^2+6000*C.a*I := by
    rw [integral_add hl.1 hr.1]
    exact add_le_add hl.2 hr.2
  have hKL := V0106SeedEntropy.normalized_seed_finite C h0 hMode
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
end ColdStartV13.V0903SeedGaussianClosed

#assert_standard_axioms ColdStartV13.V0903SeedGaussianClosed.local_actual
#assert_standard_axioms ColdStartV13.V0903SeedGaussianClosed.actual
