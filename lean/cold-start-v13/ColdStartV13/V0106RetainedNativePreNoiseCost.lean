import ColdStartV13.VisitLengthSurvival
import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.VisitEdropPreNoiseRateCompactor
import ColdStartV13.ComparisonEntropySchedule
import ColdStartV13.KineticLengthHistoryLaw
import ColdStartV13.V0106SeedPrior
import ColdStartV13.V0106PhysicalHeatTarget
import ColdStartV13.StandardAxiomAudit

/-! The original retained pre-noise signed estimate, without importing
the independent kinetic contraction and signed upper-bound consumers. -/
namespace ColdStartV13.V0106NativeSourceEntropy
open Set Filter MeasureTheory ProbabilityTheory InformationTheory Real
open VisitGaussianSupply VisitOuterArithmetic
open VisitLengthSurvival KineticActualHistoryAveraging
open VisitArrayConditioning ClockScheduledHstarPrice
open KineticLengthHistoryLaw RandomLengthDisintegration
open ComparisonEntropySchedule ScheduledComparisonLaw OuterTableColumns
open VisitEdropStaticRateCompactor VisitImpulseNativeRootAvLog
open ModerateInitializationEntropy GibbsCurvature HeatTail
open scoped ENNReal
noncomputable section
variable {d h : ℕ}

/-- The retained length in the kinetic recurrence is exactly the law of the
fresh two addresses read by the finite executable, at every step and dimension. -/
theorem addressed_length_law (d step : ℕ) : VisitLengthDensity.law d step = lengthScalarLaw := by
  let f : ℝ×ℝ → ℝ := fun z => sampleLength (1/16) z.1 z.2
  have hf : Measurable f := by unfold f sampleLength; fun_prop
  let g := fun ω : Realization d => (readScalar ω step 0,readScalar ω step 1)
  have hg : Measurable g :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  change (baseMeasure d).map (f ∘ g) = lengthPairLaw.map f
  rw [← Measure.map_map hf hg]
  exact congrArg (Measure.map f) (lengthPair_hasLaw (d:=d) step).map_eq

/-- The native entropy is the actual kinetic pre-noise KL for every
realized history and every fresh scalar, not merely an upper estimate. -/
theorem native_entropy (C : Data d) (n : ℕ) (ξ : ℝ)
    (history : ℕ → ℝ×ℝ) (j : ℕ) [IsProbabilityMeasure (ref C)] :
    VisitEdropPreNoiseAverage.entropy C n ξ history j =
      fun s => preNoiseEntropy C.frame n ξ (ref C) (j+1) (pastLengths (j+1) history,s) := by
  funext s
  unfold VisitEdropPreNoiseAverage.entropy preNoiseEntropy
  rw [preNoiseReference_apply]
  dsimp only
  rw [show (1 / 2 : ℝ) * s = s/2 by ring]

/-- The rooted clipped signed payoff and the local signed rate sum now
upper-bound the exact current-to-pre-refresh entropy change under the
retained scalar law. No equality-of-laws or finite incoming KL on a
*different* measure is assumed. -/
theorem retained_native_preNoise_cost (C : Data d) (hH : h+1=C.H) (hh : h≤C.k) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j time step : ℕ) :
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    let past := pastLengths (j+1) history
    let Λ := phaseLaw C.frame h ξ history (j+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (j+1)).1
    let H := sourcePhaseEntropy C.frame h ξ (j+1) (gibbs (J (scaledPotential C.U C.a))) past
    let A := fun s => preNoiseEntropy C.frame h ξ (ref C) (j+1) (past,s)
    H ≠ ⊤ →
    (∀ᵐ s ∂lengthScalarLaw, A s < ⊤) ∧
    Integrable (fun s => (A s).toReal) lengthScalarLaw ∧
    (∫ s,(A s).toReal ∂lengthScalarLaw)-H.toReal ≤
      (∫ o,∫ w, VisitEdropRootClockClip.clipped (h:=h) C ξ history j time step (o,w)
        ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d)+localTotal C step Λ := by
  intro past Λ H A hHfin
  let : IsProbabilityMeasure (ref C) := prior_probability C
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (j+1)).1
  have hOld : klDiv Λ ((heatLaw (ref C) 1).prod (stdGaussian (Space d))) = H := by
    change klDiv Λ _ = klDiv (pastKernel _ _ _ _ _) _
    rw [pastKernel_eq_frozenPhase,physical_heat_target]
  have hb := VisitEdropPreNoiseRateCompactor.actual C hH hh ξ history j time step (hOld.trans_ne hHfin)
  change (∀ᵐ s ∂VisitLengthDensity.law d step,
      VisitEdropPreNoiseAverage.entropy C h ξ history j s < ⊤) ∧ _ ∧ _ at hb
  have hNew : VisitEdropPreNoiseAverage.entropy C h ξ history j = A :=
    native_entropy C h ξ history j
  change klDiv (phaseLaw C.frame h ξ history (j+1))
      ((heatLaw (ref C) 1).prod (stdGaussian (Space d))) = H at hOld
  rw [addressed_length_law, hNew, hOld] at hb
  exact hb

end
end ColdStartV13.V0106NativeSourceEntropy

#assert_standard_axioms ColdStartV13.V0106NativeSourceEntropy.addressed_length_law
#assert_standard_axioms ColdStartV13.V0106NativeSourceEntropy.native_entropy
#assert_standard_axioms ColdStartV13.V0106NativeSourceEntropy.retained_native_preNoise_cost

#print axioms ColdStartV13.V0106NativeSourceEntropy.addressed_length_law
#print axioms ColdStartV13.V0106NativeSourceEntropy.native_entropy
#print axioms ColdStartV13.V0106NativeSourceEntropy.retained_native_preNoise_cost
